/* Force-included when compiling src/libc on the host so its symbols don't
   clash with the host glibc the test driver links against. */
#define snprintf jl_snprintf
#define vsnprintf jl_vsnprintf
#define sprintf jl_sprintf
#define strtod jl_strtod
#define strtol jl_strtol
#define strtoull jl_strtoull
#define atoi jl_atoi
#define fmod jl_fmod
#define floor jl_floor
#define trunc jl_trunc
#define sqrt jl_sqrt
#define memcpy jl_memcpy
#define memmove jl_memmove
#define memset jl_memset
#define memcmp jl_memcmp
#define strlen jl_strlen
#define strcmp jl_strcmp
#define strncmp jl_strncmp
#define strcpy jl_strcpy
#define errno jl_errno
