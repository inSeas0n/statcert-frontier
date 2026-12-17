cmake_minimum_required(VERSION 3.20)
project(statcert_avx512 VERSION 1.0.0 LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

option(STATCERT_ENABLE_AVX512 "Enable compile-time AVX-512F ISA targeting" OFF)

add_library(statcert_avx512 SHARED csrc/statcert_avx512.cpp)
target_include_directories(statcert_avx512 PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/csrc)

if(MSVC)
    target_compile_options(statcert_avx512 PRIVATE /O2 /fp:precise /W3 /EHsc /MT)
    if(STATCERT_ENABLE_AVX512)
        target_compile_options(statcert_avx512 PRIVATE /arch:AVX512)
    endif()
else()
    target_compile_options(statcert_avx512 PRIVATE -O2 -ffp-contract=off -Wall -Wextra)
    if(STATCERT_ENABLE_AVX512)
        target_compile_options(statcert_avx512 PRIVATE -mavx512f)
    endif()
endif()
