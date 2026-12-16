module
public import ErdosPosa.CoreClose
public import ErdosPosa.CoreIncidence

@[expose] public section
namespace ErdosPosa

def exchangeD (b : Nat) := 2*(6*b)
def exchangeL (b : Nat) := 16*b*(exchangeD b*exchangeD b)
def exchangeT (b : Nat) := 8*exchangeD b*exchangeL b
def exchangeHalf (b : Nat) := 8*exchangeD b*exchangeT b*exchangeL b
def exchangeCost (b M w m : Nat) :=
  max ((2*exchangeHalf b+1)*(3*(M*logBudget (12*w))+2*m))
    ((2*(exchangeD b*exchangeD b)+2)*(2*exchangeHalf b))

/-- The §4 retirement theorem. Unlike the earlier relative reduction, this
proves the dense-vs-sparse split and constructs the sparse exchange on the
actual incidence graph. Its substantive inputs are §2 and the excluded-grid
consequence for H. -/
theorem checkpoint_retirement {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {b w M : Nat} (ps : List P) (hps : ps.Nodup)
    (allP : ∀ p, p ∈ ps) (pairs : List (P×P))
    (hPairs : ∀ {i j}, H.adj i j → (i,j) ∈ pairs ∨ (j,i) ∈ pairs)
    (anchor : P) (hc : Connected H) (hb : 0 < b) (hw : 0 < w)
    (enum : List V) (hEnum : ∀ v, R v → v ∈ enum)
    (tw : TreeDecomposition G R w) (hm : HasModel H G R)
    (denseWitness : ∀ Q : Type, SmallDenseWitness Q b M)
    (excluded : ∀ (Q : Type) (K : Graph Q) (A : Region Q) (Aenum : List Q),
      (∀ v, A v → v ∈ Aenum) → (¬HasModel H K A) → Nonempty (TreeDecomposition K A b)) :
    Nonempty (Retirement H G R (exchangeCost b M w pairs.length)) := by
  classical
  let D := exchangeD b
  let L := exchangeL b
  let T := exchangeT b
  let t := exchangeHalf b
  let cost := exchangeCost b M w pairs.length
  have hD : 2 ≤ D := by dsimp [D,exchangeD]; omega
  have hq : 0 < D*D := Nat.mul_pos (by omega) (by omega)
  have hL : 0 < L := Nat.mul_pos (by omega) hq
  have hDT : 0 < D*T := Nat.mul_pos (by omega)
    (Nat.mul_pos (by omega) hL)
  have ht : L ≤ t := Nat.le_mul_of_pos_left L
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) hL))
  have hfoot : L*(4*D*T+1) ≤ 2*t := by
    have h₁ : 4*(D*T)+1 ≤ 16*(D*T) := by omega
    have h₂ := Nat.mul_le_mul_left L h₁
    have calcEq : L*(16*(D*T)) = 2*(8*D*T*L) := by
      rw [show (16:Nat)=2*8 by decide]; ac_rfl
    have calcEq' : 4*D*T=4*(D*T) := by ac_rfl
    change L*(4*D*T+1) ≤ 2*(8*D*T*L)
    simpa only [calcEq,←calcEq'] using h₂
  have hcost : (2*(D*D)+2)*(2*t) ≤ cost := Nat.le_max_right _ _
  obtain ⟨B,hBN,hBR,hB,hmin⟩ := choose_active_core (d := 2*t) (H := H) (G := G)
    enum (fun {_} h => hEnum _ h)
  have hBne : B ≠ [] := by
    intro h
    subst B
    exact empty_core_excludes hc anchor hB hm
  by_cases hr : Nonempty (Retirement H G R cost)
  · exact hr
  · have sp : CoreStarSparse G R B D := by
      intro Q K S xs hx hpos
      by_cases hden : D*xs.length ≤ arcCount K xs
      · obtain ⟨r⟩ := dense_alternative anchor hc (corePieces hB hBN)
          (coreIncidenceModel G R B) (coreIncidence_active hBR) Subtype.val
          (fun _ _ h => h) (fun _ _ h => h)
          (fun x _ hv => (actualComponent_active hv).2 x.property)
          S tw xs hx hw hpos hden (denseWitness Q) (excluded Q K) ps hps allP pairs hPairs
        exact False.elim (hr ⟨r.weaken (Nat.le_max_left _ _)⟩)
      · exact Nat.lt_of_not_ge hden
    exact retire_from_sparse_exchange hc ⟨anchor⟩ hB hBN hmin
      (fun I hsub hfree => excluded V G I enum (fun v hI => hEnum v (hsub hI)) hfree)
      hb hq ht hfoot hcost
      (actual_sparse_data hb hD rfl hBN (List.length_pos_iff.mpr hBne) hBR hB enum hEnum sp)

end ErdosPosa
