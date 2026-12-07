cmake_minimum_required(VERSION 3.16)
project(fmm_fsi LANGUAGES CXX)

# Standalone solid-harmonic FMM with the analytic force-gradient pass (extracted from rumi-cpp src/gravity).
# Needs Kokkos (set Kokkos_ROOT or CMAKE_PREFIX_PATH).
find_package(Kokkos REQUIRED)
enable_testing()

add_library(fmm STATIC src/fmm.cpp)
target_include_directories(fmm PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/src)
target_link_libraries(fmm PUBLIC Kokkos::kokkos)
target_compile_features(fmm PUBLIC cxx_std_20)

# Unit test against direct summation (the rumi-cpp ctest case fmm_unit, unchanged)
add_executable(fmm-test tests/fmm_test.cpp)
target_include_directories(fmm-test PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/tests/support)
target_link_libraries(fmm-test fmm)
add_test(NAME fmm_unit COMMAND fmm-test)
set_tests_properties(fmm_unit PROPERTIES ENVIRONMENT "OMP_NUM_THREADS=1;OMP_PROC_BIND=false")

# The gradient pass must return an exact gradient field, also at mixed order (symplecticity of the midpoint kick)
add_executable(grad-symmetry-test tests/grad_symmetry_test.cpp)
target_link_libraries(grad-symmetry-test fmm)
add_test(NAME grad_symmetry COMMAND grad-symmetry-test)
set_tests_properties(grad_symmetry PROPERTIES ENVIRONMENT "OMP_NUM_THREADS=1;OMP_PROC_BIND=false")

file(GLOB EXAMPLES examples/*.cpp)
foreach(ex ${EXAMPLES})
    get_filename_component(name ${ex} NAME_WE)
    add_executable(${name} ${ex})
    target_link_libraries(${name} fmm)
endforeach()
