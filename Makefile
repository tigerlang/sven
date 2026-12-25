CC ?= gcc
OS := $(shell uname -s)
ARCH := $(if $(filter arm64 aarch64,$(shell uname -m)),arm64,x86_64)
CXXLIB := -lstdc++
EXE :=
CVC5_FLAVOR := static
ifeq ($(OS),Darwin)
CVC5_OS := macOS
CXXLIB := -lc++
else ifneq (,$(findstring MINGW,$(OS)))
CVC5_OS := Win64
CVC5_FLAVOR := shared
CVC5_SHARED := 1
RUNTIME_DLLS := libcvc5.dll libc++.dll
EXE := .exe
SYSLIBS := -lpsapi -lws2_32
CFLAGS_OS := -D__USE_MINGW_ANSI_STDIO=1
else
CVC5_OS := Linux
endif
CVC5_PACKAGE := cvc5-$(CVC5_OS)-$(ARCH)-$(CVC5_FLAVOR)
LLVM_CONFIG ?= $(firstword $(shell command -v llvm-config-18 /opt/homebrew/opt/llvm@18/bin/llvm-config \
               /usr/local/opt/llvm@18/bin/llvm-config llvm-config 2>/dev/null))
CVC5_VERSION := 1.5.0
CVC5 ?= $(if $(wildcard third_party/cvc5),third_party/cvc5,/opt/cvc5)
PREFIX ?= /usr/local

CFLAGS = -std=c11 -O2 -g -Wall -Wextra -Wno-unused-parameter -Wno-switch -D_GNU_SOURCE -DCVC5_STATIC_DEFINE $(CFLAGS_OS) \
         -I$(CVC5)/include $(filter-out -std=%,$(shell $(LLVM_CONFIG) --cflags))
ifeq ($(CVC5_SHARED),1)
CVC5_LIBS = $(CVC5)/lib/libcvc5.dll.a
else
CVC5_LIBS = $(CVC5)/lib/libcvc5.a $(wildcard $(CVC5)/lib/libpicpolyxx.a) $(CVC5)/lib/libpicpoly.a \
            $(CVC5)/lib/libcadical.a $(CVC5)/lib/libmpfr.a $(CVC5)/lib/libgmpxx.a $(CVC5)/lib/libgmp.a
endif
LDLIBS = $(CVC5_LIBS) $(shell $(LLVM_CONFIG) --ldflags --libs --system-libs) \
         $(CXXLIB) -lm -lpthread -lz $(SYSLIBS)

SOURCES := $(wildcard src/*.c src/verify/*.c)
OBJECTS := $(SOURCES:src/%.c=obj/%.o)

sven$(EXE): $(OBJECTS)
	$(CC) $(OBJECTS) $(LDLIBS) -o $@
ifneq (,$(RUNTIME_DLLS))
	cp $(addprefix $(CVC5)/bin/,$(RUNTIME_DLLS)) .
endif

obj/%.o: src/%.c $(wildcard src/*.h src/verify/*.h)
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS) -c $< -o $@

test: sven$(EXE)
	tests/run.sh

install: sven$(EXE)
	mkdir -p $(DESTDIR)$(PREFIX)/bin $(DESTDIR)$(PREFIX)/lib/sven/std
	install -m755 sven$(EXE) $(DESTDIR)$(PREFIX)/bin/
	install -m644 lib/std/*.sven $(DESTDIR)$(PREFIX)/lib/sven/std/

cvc5:
	mkdir -p third_party
	curl -sSL -o third_party/cvc5.zip https://github.com/cvc5/cvc5/releases/download/cvc5-$(CVC5_VERSION)/$(CVC5_PACKAGE).zip
	unzip -q third_party/cvc5.zip -d third_party
	mv third_party/$(CVC5_PACKAGE) third_party/cvc5
	rm third_party/cvc5.zip

clean:
	rm -rf obj sven sven.exe $(RUNTIME_DLLS)

.PHONY: test install cvc5 clean
