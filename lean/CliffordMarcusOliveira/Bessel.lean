import CliffordMarcusOliveira.Minor

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

variable {n : Nat}

theorem ip_comm (x y : Cl n) : ip x y = ip y x := by
  unfold ip
  rw [<- trace_transpose (y * _), transpose_mul, transpose_transpose]

theorem ip_nonneg (x : Cl n) : 0 <= ip x x := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem ip_pin {q : Cl n} (h : Pin q) : ip q q = 1 := by
  rw [ip, h.ortho, trace_one, div_self (by positivity)]

theorem B_symmetric (s : Slot n) (x y : Cl n) : ip (B s x) y = ip x (B s y) := by
  unfold ip
  rw [<- B_adjoint_eq s y, B, transpose_mul, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (word s.row).transpose]
  simp only [Matrix.mul_assoc]

theorem B_orthonormal {t : Type} (s : t -> Slot n)
    (h : forall i j, Ne i j -> Odd (overlap (s i) (s j))) {q : Cl n} (hq : Pin q)
    (i j : t) [DecidableEq t] :
    ip (B (s i) q) (B (s j) q) = if i = j then 1 else 0 := by
  by_cases g : i = j
  . subst j; simp [B_symmetric, B_involution, ip_pin hq]
  . have e : ip (B (s i) q) (B (s j) q) = -ip (B (s i) q) (B (s j) q) := by
      calc
        _ = ip q (-(B (s j) (B (s i) q))) := by rw [B_symmetric, B_skew _ _ (h i j g)]
        _ = -ip q (B (s j) (B (s i) q)) := by simp [ip, neg_div]
        _ = _ := by rw [<- B_symmetric, ip_comm]
    simp only [g, ite_false]; linarith

theorem bessel {t : Type} [Fintype t] [DecidableEq t] (q : Cl n)
    (hq : ip q q = 1) (f : t -> Cl n)
    (hf : forall i j, ip (f i) (f j) = if i = j then 1 else 0) :
    (univ.sum fun i => ip q (f i) ^ 2) <= 1 := by
  let p := univ.sum fun i => ip q (f i) .* f i
  have proj (x : Cl n) : ip x p = univ.sum fun i => ip q (f i) * ip x (f i) := by
    simp [p, ip, trace_sum, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  have pq : ip q p = univ.sum fun i => ip q (f i) ^ 2 := by simp [proj, pow_two]
  have pp : ip p p = ip q p := by
    rw [proj, pq]
    apply Finset.sum_congr rfl
    intro i _
    rw [ip_comm p, proj]
    simp [hf, mul_ite, pow_two]
  have expand (x y : Cl n) : ip (x-y) (x-y) = ip x x - ip x y - (ip y x - ip y y) := by
    simp [ip, transpose_sub, sub_mul, mul_sub, sub_div]
  have a := ip_nonneg (q - p)
  rw [expand, ip_comm p, pp, hq, pq] at a
  linarith

def rMinor (O : Sq n Real) (s : Slot n) : Real := (O.submatrix s.row s.col).det ^ 2

/-- The odd-intersection real minor inequality, including mixed sizes. -/
theorem odd_minor {t : Type} [Fintype t] (s : t -> Slot n)
    (h : forall i j, Ne i j -> Odd (overlap (s i) (s j))) (O : Sq n Real) (ho : Orth O) :
    (univ.sum fun i => rMinor O (s i)) <= 1 := by
  classical
  cases pin_lift O ho with | intro q hq =>
  cases hq with | intro hp hc =>
  have e := bessel q (ip_pin hp) (fun i => B (s i) q) (fun i j => B_orthonormal s h hp i j)
  simpa only [minor_identity O ho q hp hc, mul_pow, <- pow_mul, mul_comm _ (2 : Nat),
    show forall k : Nat, O.det ^ (2*k) = 1 by intro k; rw [pow_mul, ho.det_sq, one_pow],
    one_mul, rMinor] using e

end CliffordMarcusOliveira
