import CliffordMarcusOliveira.Identity

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

variable {n : Nat}

def complexify (O : Sq n Real) : Sq n Complex := Complex.ofRealHom.mapMatrix O

theorem complexify_unitary (O : Sq n Real) (h : Orth O) : Unitary (complexify O) := by
  have ht : (complexify O).conjTranspose = complexify O.transpose := by
    ext i j : 2
    change star (O j i : Complex) = (O j i : Complex)
    simp
  rw [Unitary, ht]
  unfold complexify
  rw [<- map_mul, h.other, map_one]

theorem real_minor (O : Sq n Real) (s : Slot n) : m (complexify O) s = rMinor O s := by
  change Complex.normSq (Complex.ofRealHom.mapMatrix (O.submatrix s.row s.col)).det = _
  rw [<- RingHom.map_det]
  simp [rMinor, pow_two]

theorem F_floor (O : Sq 6 Real) (h : Orth O) : 1 <= F (complexify O) := by
  have e := tao_identity _ (complexify_unitary O h)
  simp only [T6, real_minor] at e
  linarith [T6_real O h]

def permMat (p : Perm n) : Sq n Real := of fun i j => if p i = j then 1 else 0

theorem perm_orth (p : Perm n) : Orth (permMat p) := by
  apply mul_eq_one_comm.mp
  ext i j
  simp [mul_apply, permMat, one_apply, p.injective.eq_iff, eq_comm]

def double5 : Perm 6 :=
  Equiv.ofBijective ![0,2,4,1,3,5] (by
    apply Finite.injective_iff_bijective.mp
    decide +kernel)

theorem F_attain : F (complexify (permMat double5)) = 1 := by
  let O := permMat double5
  have ho : Orth O := perm_orth _
  have he : O.submatrix (tauRow 0) (tauCol 0) = 1 := by
    have k : forall i j, double5 (tauRow 0 i) = tauCol 0 j <-> i = j := by decide +kernel
    ext i j
    simp [O, permMat, one_apply, k]
  have e : rMinor O (triple 0) = 1 := by
    change (O.submatrix (tauRow 0) (tauCol 0)).det ^ 2 = 1
    rw [he, det_one, one_pow]
  have hle : 1 <= univ.sum fun i => rMinor O (triple i) := by
    rw [<- e]
    exact Finset.single_le_sum (f := fun i => rMinor O (triple i))
      (fun _ _ => sq_nonneg _) (mem_univ 0)
  have h := tao_identity _ (complexify_unitary O ho)
  simp only [T6, real_minor] at h
  change F (complexify O) = 1
  linarith [F_floor O ho]

theorem real_minimum :
    IsLeast {x : Real | Exists fun O => Orth O /\ F (complexify O) = x} 1 := by
  constructor
  . exact Exists.intro _ (And.intro (perm_orth double5) F_attain)
  . intro x hx
    cases hx with | intro O he =>
    rw [<- he.2]
    exact F_floor O he.1

end CliffordMarcusOliveira
