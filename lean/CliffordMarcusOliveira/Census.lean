import CliffordMarcusOliveira.Patterns

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- Enumerate permutations bijectively by consecutive deletion of the first image. -/
def census : (n : Nat) -> (Perm (n+1) -> Nat) -> Nat
  | 0, f => f 1
  | k+1, f => univ.sum fun i : Fin (k+2) =>
      census k (fun p => f (Equiv.Perm.decomposeFin'Symm i p))

theorem census_sum (n : Nat) (f : Perm (n+1) -> Nat) :
    census n f = univ.sum f := by
  induction n with
  | zero =>
    rw [census, Fintype.sum_eq_single 1]
    exact fun p hp => (hp (Equiv.ext (fun i => Fin.ext (by omega)))).elim
  | succ k ih =>
    rw [census, <- Equiv.sum_comp Equiv.Perm.decomposeFin'.symm f, Fintype.sum_prod_type]
    simp only [ih, Equiv.Perm.decomposeFin'_symm]

def score (p : Perm 6) : Nat :=
  if Fp p = 1 /\ Tp p = 1 then 1 else if Fp p = 5 /\ Tp p = 0 then 721 else 0

def blockScore (a : Fin 6) (b : Fin 5) : Nat :=
  census 3 (fun p => score
    (Equiv.Perm.decomposeFin'Symm a (Equiv.Perm.decomposeFin'Symm b p)))

-- Split the reductions by the first two Lehmer digits to bound kernel memory.
theorem cell00 : blockScore 0 0 = 7224 := by decide +kernel
theorem cell01 : blockScore 0 1 = 7224 := by decide +kernel
theorem cell02 : blockScore 0 2 = 7224 := by decide +kernel
theorem cell03 : blockScore 0 3 = 14424 := by decide +kernel
theorem cell04 : blockScore 0 4 = 7224 := by decide +kernel
theorem cell10 : blockScore 1 0 = 7224 := by decide +kernel
theorem cell11 : blockScore 1 1 = 14424 := by decide +kernel
theorem cell12 : blockScore 1 2 = 7224 := by decide +kernel
theorem cell13 : blockScore 1 3 = 7224 := by decide +kernel
theorem cell14 : blockScore 1 4 = 7224 := by decide +kernel
theorem cell20 : blockScore 2 0 = 7224 := by decide +kernel
theorem cell21 : blockScore 2 1 = 14424 := by decide +kernel
theorem cell22 : blockScore 2 2 = 7224 := by decide +kernel
theorem cell23 : blockScore 2 3 = 7224 := by decide +kernel
theorem cell24 : blockScore 2 4 = 7224 := by decide +kernel
theorem cell30 : blockScore 3 0 = 7224 := by decide +kernel
theorem cell31 : blockScore 3 1 = 7224 := by decide +kernel
theorem cell32 : blockScore 3 2 = 7224 := by decide +kernel
theorem cell33 : blockScore 3 3 = 7224 := by decide +kernel
theorem cell34 : blockScore 3 4 = 14424 := by decide +kernel
theorem cell40 : blockScore 4 0 = 14424 := by decide +kernel
theorem cell41 : blockScore 4 1 = 7224 := by decide +kernel
theorem cell42 : blockScore 4 2 = 7224 := by decide +kernel
theorem cell43 : blockScore 4 3 = 7224 := by decide +kernel
theorem cell44 : blockScore 4 4 = 7224 := by decide +kernel
theorem cell50 : blockScore 5 0 = 7224 := by decide +kernel
theorem cell51 : blockScore 5 1 = 7224 := by decide +kernel
theorem cell52 : blockScore 5 2 = 7224 := by decide +kernel
theorem cell53 : blockScore 5 3 = 14424 := by decide +kernel
theorem cell54 : blockScore 5 4 = 7224 := by decide +kernel

end CliffordMarcusOliveira
