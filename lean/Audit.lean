import Misere

/-! Prints every result with the axioms behind it. Expected: `propext`, `Classical.choice`,
`Quot.sound` only. Run with `lake env lean Audit.lean`; the output is in `audit.txt`. -/

open Misere

#check outcome_54
#print axioms outcome_54
#check outcome_145
#print axioms outcome_145
#check infinite_misereQuotient_54
#print axioms infinite_misereQuotient_54
#check infinite_misereQuotient_145
#print axioms infinite_misereQuotient_145
#check not_algebraicallyPeriodic_54
#print axioms not_algebraicallyPeriodic_54
#check not_algebraicallyPeriodic_145
#print axioms not_algebraicallyPeriodic_145
#check no_two_heap_reduction_54
#print axioms no_two_heap_reduction_54
#check no_two_heap_reduction_145
#print axioms no_two_heap_reduction_145
#check one_heap_bounded_54
#print axioms one_heap_bounded_54
#check one_heap_bounded_145
#print axioms one_heap_bounded_145
#check two_heaps_bounded_54
#print axioms two_heaps_bounded_54
#check two_heaps_bounded_145
#print axioms two_heaps_bounded_145
#check hasReductionsUpTo_54
#print axioms hasReductionsUpTo_54
#check hasReductionsUpTo_145
#print axioms hasReductionsUpTo_145
#check weaklyAlgebraicallyPeriodic_54
#print axioms weaklyAlgebraicallyPeriodic_54
#check weaklyAlgebraicallyPeriodic_145
#print axioms weaklyAlgebraicallyPeriodic_145
#check AlgebraicallyPeriodic.weakly
#print axioms AlgebraicallyPeriodic.weakly
#check nimIsP_iff
#print axioms nimIsP_iff
#check not_weaklyAlgebraicallyPeriodic_nim
#print axioms not_weaklyAlgebraicallyPeriodic_nim
