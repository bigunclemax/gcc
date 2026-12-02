#define HAVE_ATEXIT

/* We default to the "aapcs-linux" ABI so that enums are int-sized by
   default.  */
#undef  ARM_DEFAULT_ABI
#define ARM_DEFAULT_ABI ARM_ABI_AAPCS_LINUX

#undef SIZE_TYPE
#define SIZE_TYPE "unsigned int"

#undef PTRDIFF_TYPE
#define PTRDIFF_TYPE "int"

#undef DEFAULT_SIGNED_CHAR
#define DEFAULT_SIGNED_CHAR  1

#define	OBJECT_FORMAT_ELF

#undef TARGET_OS_CPP_BUILTINS
#define TARGET_OS_CPP_BUILTINS()                \
do {                                            \
 	TARGET_BPABI_CPP_BUILTINS();		\
	NTO_TARGET_OS_CPP_BUILTINS();		\
	builtin_define ("__ARM__");             \
} while (0)

/*
  do not touch march yet..
   %{march=*:-march=%*} \
*/
#undef ASM_SPEC
#define ASM_SPEC \
"%{EB:-EB} %{!EB:-EL} %{EL:-EL} \
 %{fpic:--defsym __PIC__=1} \
 %{fPIC:--defsym __PIC__=2} \
 %{mcpu=*:-mcpu=%*} \
 %{mfloat-abi=*} %{mfpu=*} \
 %{mapcs-float:-mfloat} \
 -meabi=5" 

#undef LINK_LIBGCC_SPEC
#define LINK_LIBGCC_SPEC \
  "%D "

#undef STARTFILE_SPEC
#define STARTFILE_SPEC \
"%{!shared: %{pg|p:mcrt1.o;:crt1%{pie:S}.o}%s } crti.o%s crtbegin.o%s "

#undef ENDFILE_SPEC
#define ENDFILE_SPEC \
"crtend.o%s crtn.o%s"

#undef LINK_SPEC
#define LINK_SPEC \
"%{h*} %{v:-V} \
 %{b} %{Wl,*:%*} \
 %{!r:--build-id=md5} \
 --warn-shared-textrel \
 %{shared|pie:--target2=got-rel} \
 %{!r:-T%R/lib/qnx-exidx.ld} \
 " QNX_RELRO_SPEC " \
 %{static:-Bstatic} \
 %{shared} \
 %{symbolic:-Bsymbolic} \
 %{G:-G} %{MAP:-Map mapfile} \
 %{!shared: \
   %{!static: \
     %{rdynamic:-export-dynamic}} \
   --dynamic-linker /usr/lib/ldqnx.so.2} \
 -m armnto -X \
 %{EB:-EB} %{!EB:-EL} %{EL:-EL} "

#undef CPP_APCS_PC_DEFAULT_SPEC
#define CPP_APCS_PC_DEFAULT_SPEC "-D__APCS_32__"

#undef	SUBTARGET_CPP_SPEC
#define	SUBTARGET_CPP_SPEC \
 QNX_SYSTEM_INCLUDES "\
 %(cpp_cpu) \
 %{!EB:-D__LITTLEENDIAN__ -D__ARMEL__} \
 %{EB:-D__BIGENDIAN__ -D__ARMEB__} \
 %{posix:-D_POSIX_SOURCE}"

#undef	CC1_SPEC
#define	CC1_SPEC " \
-mrestrict-it %{EB:-mbig-endian} %{!EB:-mlittle-endian}"

/* QNX 6.5's pthread initializers use unsigned magic values in int fields.
   C++11 treats the resulting brace initialization as a narrowing error.  */
#undef CC1PLUS_SPEC
#define CC1PLUS_SPEC "-Wno-narrowing"

/* Call the function profiler with a given profile label.
   This is _mcount on other nto's.  It is mcount on ntoarm.  Leave it,
   or make sure it is also changed in lib/c/prof/arm/profile.h.  */
#undef ARM_FUNCTION_PROFILER
#define ARM_FUNCTION_PROFILER(STREAM, LABELNO)				\
{									\
  fprintf (STREAM, "\tpush {lr}\n");					\
  fprintf (STREAM, "\tbl\tmcount%s\n", NEED_PLT_RELOC ? "(PLT)" : "");	\
}

#undef SUBTARGET_EXTRA_SPECS
#define SUBTARGET_EXTRA_SPECS                           \
  { "subtarget_asm_float_spec", SUBTARGET_ASM_FLOAT_SPEC }, \

#undef SUBTARGET_ASM_FLOAT_SPEC
#define SUBTARGET_ASM_FLOAT_SPEC "\
 %{mapcs-float:-mfloat} %{!mhard-float:-mfpu=softvfp} %{mhard-float:-mfpu=vfpv3}"

#undef CLEAR_INSN_CACHE
#define CLEAR_INSN_CACHE(BEG, END)                                      \
{                                                                       \
 register unsigned long _beg __asm ("a1") = (unsigned long) (BEG);      \
  register unsigned long _len __asm ("a2") = (unsigned long) (END) - (unsigned long) (BEG); \
  register unsigned long _flg __asm ("a3") = 0x1000000;			\
  __asm __volatile ("bl	msync"						\
                    : "=r" (_beg)					\
                    : "r" (_beg), "r" (_len), "r" (_flg) : "lr");		\
}

#undef  DEFAULT_STRUCTURE_SIZE_BOUNDARY
#define DEFAULT_STRUCTURE_SIZE_BOUNDARY 8

#define USE_OLD_ATBASE

#define SUBTARGET_OVERRIDE_OPTIONS		\
	NTO_OVERRIDE_ALIGNED_ACCESS

#define NTO_OVERRIDE_ALIGNED_ACCESS
