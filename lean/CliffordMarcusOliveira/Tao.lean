import CliffordMarcusOliveira.Identity

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

def zeta : Complex := Complex.mk (-1/2) (Real.sqrt 3 / 2)

theorem zeta_sum : 1 + zeta + zeta^2 = 0 := by
  have h := Real.sq_sqrt (by norm_num : (0 : Real) <= 3)
  apply Complex.ext <;> simp [zeta, pow_two] <;>
    first | ring1 | linear_combination -h/4

theorem zeta_cube : zeta^3 = 1 := by
  linear_combination (zeta-1) * zeta_sum

theorem zeta_star : star zeta = zeta^2 := by
  have e : star zeta = -(1 + zeta) := by
    apply Complex.ext <;> simp [zeta]; ring
  rw [e]
  linear_combination -zeta_sum

def tao : Sq 6 Complex := of fun i j => zeta^(phase6 i j) / (Real.sqrt 6 : Complex)

private def diff (i j t : Fin 6) := (phase6 i t + 2 * phase6 j t) % 3

private theorem counts : forall i j : Fin 6, forall r : Fin 3,
    (univ.filter fun t => diff i j t = r.val).card =
      if i = j then (if r = 0 then 6 else 0) else 2 := by decide +kernel

private theorem ortho_sum (i j : Fin 6) :
    (univ.sum fun t => zeta ^ diff i j t) = if i = j then 6 else 0 := by
  have e (t : Fin 6) : zeta ^ diff i j t =
      univ.sum (fun r : Fin 3 => if diff i j t = r.val then zeta ^ r.val else 0) := by
    let r : Fin 3 := Fin.mk (diff i j t) (Nat.mod_lt _ (by decide))
    rw [Fintype.sum_eq_single r]
    . simp [r]
    . intro u hu
      have g : Not (diff i j t = u.val) := fun h => hu (Fin.ext h.symm)
      simp [g]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [<- Finset.sum_filter, Finset.sum_const, counts, nsmul_eq_mul, Fin.sum_univ_three]
  by_cases h : i = j
  . norm_num [h]
  . norm_num [h]
    linear_combination 2 * zeta_sum

theorem tao_unitary : Unitary tao := by
  have hr : (Real.sqrt 6 : Complex)^2 = 6 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : Real) <= 6)
  unfold Unitary
  ext i j : 2
  have e (t : Fin 6) : tao i t * tao.conjTranspose t j = zeta ^ diff i j t / 6 := by
    simp only [tao, of_apply, conjTranspose_apply, Complex.star_def, div_eq_mul_inv, <- Complex.ofReal_inv, map_mul, map_pow,
      Complex.conj_ofReal, show (starRingEnd Complex) zeta = zeta ^ 2 from zeta_star]
    rw [mul_mul_mul_comm, <- pow_two, Complex.ofReal_inv, inv_pow, hr, <- pow_mul, <- pow_add]
    rw [pow_eq_pow_mod _ zeta_cube]; rfl
  simp only [mul_apply, e, one_apply, div_eq_mul_inv, <- Finset.sum_mul, ortho_sum]
  split <;> norm_num

theorem tao_zero (t : Fin 45) : m tao (zeroSlot t) = 0 := by
  have g := (zero_list_exact (zeroRow t 0) (zeroRow t 1) (zeroCol t 0) (zeroCol t 1)).mpr
    (Exists.intro t (by simp))
  change Complex.normSq (tao.submatrix (zeroRow t) (zeroCol t)).det = _
  rw [det_fin_two]
  simp only [submatrix_apply, tao, of_apply, div_mul_div_comm, <- pow_add]
  rw [pow_eq_pow_mod _ zeta_cube, g.2.2, <- pow_eq_pow_mod _ zeta_cube, sub_self]
  simp

theorem tao_F : F tao = 0 := Finset.sum_eq_zero fun t _ => tao_zero t

theorem tao_T6 : T6 tao = 5/4 := by linarith [tao_identity tao tao_unitary, tao_F]

end CliffordMarcusOliveira
