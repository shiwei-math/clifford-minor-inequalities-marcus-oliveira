import CliffordMarcusOliveira.Census

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

private def table : Fin 6 -> Fin 5 -> Nat :=
  ![![7224,7224,7224,14424,7224],
    ![7224,14424,7224,7224,7224],
    ![7224,14424,7224,7224,7224],
    ![7224,7224,7224,7224,14424],
    ![14424,7224,7224,7224,7224],
    ![7224,7224,7224,14424,7224]]

private theorem table_ok : blockScore = table := by
  funext i j
  fin_cases i <;> fin_cases j
  . exact cell00
  . exact cell01
  . exact cell02
  . exact cell03
  . exact cell04
  . exact cell10
  . exact cell11
  . exact cell12
  . exact cell13
  . exact cell14
  . exact cell20
  . exact cell21
  . exact cell22
  . exact cell23
  . exact cell24
  . exact cell30
  . exact cell31
  . exact cell32
  . exact cell33
  . exact cell34
  . exact cell40
  . exact cell41
  . exact cell42
  . exact cell43
  . exact cell44
  . exact cell50
  . exact cell51
  . exact cell52
  . exact cell53
  . exact cell54

private theorem survey (f : Perm 6 -> Nat) :
    univ.sum f = (univ.sum fun a : Fin 6 => univ.sum fun b : Fin 5 =>
      census 3 (fun p => f
        (Equiv.Perm.decomposeFin'Symm a (Equiv.Perm.decomposeFin'Symm b p)))) := by
  rewrite [<- census_sum 5, census]
  apply Finset.sum_congr rfl
  intro i _
  rw [census]

theorem census_value : univ.sum score = 259920 := by
  have e : univ.sum score = univ.sum (fun i => univ.sum (blockScore i)) := survey score
  rewrite [table_ok] at e
  exact e.trans (by decide +kernel)

private def hist {t : Type} [Fintype t] (f g : t -> Nat) (u v : Nat) : Nat :=
  univ.sum fun p => if f p = u /\ g p = v then 1 else 0

private theorem decode {t : Type} [Fintype t] (f g : t -> Nat) (ht : Fintype.card t = 720)
    (h : univ.sum (fun p => if f p = 1 /\ g p = 1 then 1 else
      if f p = 5 /\ g p = 0 then 721 else 0) = 259920) :
    (hist f g 1 1 = 360 /\ hist f g 5 0 = 360) /\ forall p, f p + 4 * g p = 5 := by
  have h1 : hist f g 1 1 + 721 * hist f g 5 0 = 259920 := by
    unfold hist
    rw [Finset.mul_sum, <- Finset.sum_add_distrib, <- h]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> omega
  have e : univ.sum (fun _ : t => (1 : Nat)) = 720 := by simp [ht]
  have b : hist f g 1 1 <= 720 := by
    rw [<- e]
    unfold hist
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  have c : hist f g 1 1 = 360 /\ hist f g 5 0 = 360 := by omega
  refine And.intro c ?_
  intro p
  let u := fun p => if f p = 1 /\ g p = 1 then 1 else 0
  let v := fun p => if f p = 5 /\ g p = 0 then 1 else 0
  have mass : univ.sum (fun p => u p + v p) = univ.sum (fun _ : t => (1 : Nat)) := by
    rw [Finset.sum_add_distrib, show univ.sum u = 360 from c.1,
      show univ.sum v = 360 from c.2, e]
  have eq := (Finset.sum_eq_sum_iff_of_le (s := univ) (f := fun p => u p + v p)
    (g := fun _ => 1) (by intro z _; unfold u v; split_ifs <;> omega)).mp mass p (mem_univ _)
  unfold u v at eq
  split_ifs at eq <;> omega

def countPair := hist Fp Tp

private theorem six_card : Fintype.card (Perm 6) = 720 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

theorem pair_counts : countPair 1 1 = 360 /\ countPair 5 0 = 360 :=
  (decode Fp Tp six_card census_value).1

theorem perm_identity (p : Perm 6) : Fp p + 4 * Tp p = 5 :=
  (decode Fp Tp six_card census_value).2 p

theorem tao_identity (U : Sq 6 Complex) (h : Unitary U) : F U + 4 * T6 U = 5 := by
  have perm (p : Perm 6) :
      (univ.sum fun i => (incidence (zeroSlot i) p : Real)) +
      4 * (univ.sum fun i => (incidence (triple i) p : Real)) = 5 := by
    exact_mod_cast perm_identity p
  unfold F T6
  simp only [signed_transfer U h]
  rewrite [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Fin 10))),
    Finset.mul_sum, <- Finset.sum_add_distrib]
  calc
    _ = univ.sum (fun p : Perm 6 => weight U p * 5) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [<- Finset.mul_sum, <- Finset.mul_sum, mul_left_comm (4 : Real),
        <- mul_add, perm]
    _ = 5  := by rw [<- Finset.sum_mul, weight_mass U h, one_mul]

theorem T6_bound (U : Sq 6 Complex) (h : Unitary U) : T6 U <= 5/4 := by
  have hn : 0 <= F U := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  linarith [tao_identity U h]

end CliffordMarcusOliveira
