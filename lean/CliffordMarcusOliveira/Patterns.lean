import CliffordMarcusOliveira.Bessel
import CliffordMarcusOliveira.Transfer

noncomputable section
namespace CliffordMarcusOliveira
open Matrix Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def left5 (i : Fin 5) : Fin 2 -> Fin 5 := ![i+4,i+1]
def right5 (i : Fin 5) : Fin 2 -> Fin 5 := ![i+3,i+2]

def cycle5 (i : Fin 5) : Slot 5 :=
  Slot.mk 2 (left5 i) (right5 i)
    ((by decide +kernel : forall t, Function.Injective (left5 t)) i)
    ((by decide +kernel : forall t, Function.Injective (right5 t)) i)

theorem cycle_odd : forall i j, Ne i j -> overlap (cycle5 i) (cycle5 j) = 1 := by
  decide +kernel

def tauRow : Fin 10 -> Fin 3 -> Fin 6 :=
  ![![4,1,5], ![0,2,5], ![1,3,5], ![2,4,5], ![3,0,5], 
      ![3,2,5], ![4,3,5], ![0,4,5], ![1,0,5], ![2,1,5]]
def tauCol : Fin 10 -> Fin 3 -> Fin 6 :=
  ![![3,2,5], ![4,3,5], ![0,4,5], ![1,0,5], ![2,1,5], 
      ![3,2,0], ![4,3,1], ![0,4,2], ![1,0,3], ![2,1,4]]

def triple (i : Fin 10) : Slot 6 :=
  Slot.mk 3 (tauRow i) (tauCol i)
    ((by decide +kernel : forall t, Function.Injective (tauRow t)) i)
    ((by decide +kernel : forall t, Function.Injective (tauCol t)) i)

theorem triple_odd : forall i j, Ne i j -> overlap (triple i) (triple j) = 3 := by
  decide +kernel

/-- Tao exponents, with infinity last. -/
def phase6 (i j : Fin 6) : Nat :=
  if i = 5 \/ j = 5 then 0 else
    ![0,1,2,2,1] (Fin.ofNat 5 ((i.val + 5 - j.val) % 5))

def zeroRow : Fin 45 -> Fin 2 -> Fin 6 :=
  ![![0,1], ![0,1], ![0,1], ![0,2], ![0,2], 
      ![0,2], ![0,3], ![0,3], ![0,3], ![0,4], 
      ![0,4], ![0,4], ![0,5], ![0,5], ![0,5], 
      ![1,2], ![1,2], ![1,2], ![1,3], ![1,3], 
      ![1,3], ![1,4], ![1,4], ![1,4], ![1,5], 
      ![1,5], ![1,5], ![2,3], ![2,3], ![2,3], 
      ![2,4], ![2,4], ![2,4], ![2,5], ![2,5], 
      ![2,5], ![3,4], ![3,4], ![3,4], ![3,5], 
      ![3,5], ![3,5], ![4,5], ![4,5], ![4,5]]
def zeroCol : Fin 45 -> Fin 2 -> Fin 6 :=
  ![![0,4], ![1,2], ![3,5], ![0,3], ![1,5], 
      ![2,4], ![0,2], ![1,3], ![4,5], ![0,1], 
      ![2,5], ![3,4], ![0,5], ![1,4], ![2,3], 
      ![0,1], ![2,3], ![4,5], ![0,3], ![1,4], 
      ![2,5], ![0,5], ![1,3], ![2,4], ![0,2], 
      ![1,5], ![3,4], ![0,5], ![1,2], ![3,4], 
      ![0,2], ![1,4], ![3,5], ![0,4], ![1,3], 
      ![2,5], ![0,4], ![1,5], ![2,3], ![0,1], 
      ![2,4], ![3,5], ![0,3], ![1,2], ![4,5]]

def zeroSlot (i : Fin 45) : Slot 6 :=
  Slot.mk 2 (zeroRow i) (zeroCol i)
    ((by decide +kernel : forall t, Function.Injective (zeroRow t)) i)
    ((by decide +kernel : forall t, Function.Injective (zeroCol t)) i)

def zeroSpec (i j a b : Fin 6) : Prop :=
  i < j /\ a < b /\ (phase6 i a + phase6 j b) % 3 = (phase6 i b + phase6 j a) % 3

instance (i j a b : Fin 6) : Decidable (zeroSpec i j a b) := by unfold zeroSpec; infer_instance

theorem zero_list_exact : forall i j a b : Fin 6,
    zeroSpec i j a b <-> Exists fun t =>
      zeroRow t 0 = i /\ zeroRow t 1 = j /\ zeroCol t 0 = a /\ zeroCol t 1 = b := by
  decide +kernel

theorem zero_list_unique : forall i j,
    zeroRow i 0 = zeroRow j 0 -> zeroRow i 1 = zeroRow j 1 ->
    zeroCol i 0 = zeroCol j 0 -> zeroCol i 1 = zeroCol j 1 -> i = j := by
  decide +kernel

def W (V : Sq 5 Complex) := univ.sum fun i => m V (cycle5 i)
def T6 (U : Sq 6 Complex) := univ.sum fun i => m U (triple i)
def F (U : Sq 6 Complex) := univ.sum fun i => m U (zeroSlot i)
def Fp (p : Perm 6) : Nat := univ.sum fun i => incidence (zeroSlot i) p
def Tp (p : Perm 6) : Nat := univ.sum fun i => incidence (triple i) p

theorem W_real (O : Sq 5 Real) (h : Orth O) :
    (univ.sum fun i => rMinor O (cycle5 i)) <= 1 :=
  odd_minor cycle5 (fun i j g => by rw [cycle_odd i j g]; decide) O h

theorem T6_real (O : Sq 6 Real) (h : Orth O) :
    (univ.sum fun i => rMinor O (triple i)) <= 1 :=
  odd_minor triple (fun i j g => by rw [triple_odd i j g]; decide) O h

end CliffordMarcusOliveira
