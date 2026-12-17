module
public import BHPT.NibbleRound
public import BHPT.CoinMarginals

@[expose] public section

namespace BHPT.Nibble

open Coins
variable {v m : Nat} {G : Hypergraph v m}

abbrev Address (v m : Nat) := Sum (Fin m) (Fin v)

def addresses (v m : Nat) : List (Address v m) :=
  (List.finRange m).map Sum.inl ++ (List.finRange v).map Sum.inr

theorem address_mem (a : Address v m) : a∈addresses v m := by
  cases a with
  | inl e => exact List.mem_append_left _ (List.mem_map.mpr ⟨e,List.mem_finRange e,rfl⟩)
  | inr x => exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩)

theorem addresses_nodup (v m : Nat) : (addresses v m).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.Pairwise.map Sum.inl (fun _ _ h e => h (Sum.inl.inj e)) (List.nodup_finRange m),
    List.Pairwise.map Sum.inr (fun _ _ h e => h (Sum.inr.inj e)) (List.nodup_finRange v),?_⟩
  intro a ha b hb h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
  cases h

def touching (S : State G) (X : List (Fin v)) (e : Fin m) : Bool :=
  (G.support e).all S.active && (G.support e).any (fun x => decide (x∈X))

def markedPositions (S : State G) (X : List (Fin v)) : List (Fin m) :=
  (List.finRange m).filter (touching S X)

def silence (S : State G) (X : List (Fin v)) : List (Address v m×Bool) :=
  ((markedPositions S X).map fun e => (Sum.inl e,false))++(X.map fun x => (Sum.inr x,false))

theorem silence_distinct (S : State G) (X : List (Fin v)) (nd : X.Nodup) :
    ((silence S X).map Prod.fst).Nodup := by
  simp only [silence,List.map_append,List.map_map,Function.comp_def]
  apply List.nodup_append.mpr
  refine ⟨List.Pairwise.map Sum.inl (fun _ _ h e => h (Sum.inl.inj e)) ((List.nodup_finRange m).filter _),
    List.Pairwise.map Sum.inr (fun _ _ h e => h (Sum.inr.inj e)) nd,?_⟩
  intro a ha b hb h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
  cases h

theorem survives_iff (S : State G) (X : List (Fin v))
    (active : ∀ x∈X, S.active x=true) (ω : Address v m→Bool) :
    X.all (remaining S (fun e => ω (.inl e)) (fun x => ω (.inr x))) =
      takes (silence S X) ω := by
  have right : takes (silence S X) ω = true ↔
      (∀ e∈markedPositions S X, ω (.inl e)=false) ∧ (∀ x∈X, ω (.inr x)=false) := by
    simp only [takes,silence,List.all_append,Bool.and_eq_true_iff,List.all_eq_true,List.mem_map]
    constructor
    · intro h
      refine ⟨fun e he => ?_,fun x hx => ?_⟩
      · have he' := h.1 ((.inl e),false) ⟨e,he,rfl⟩
        cases q : ω (.inl e) <;> simp [validBit,q] at *
      · have hx' := h.2 ((.inr x),false) ⟨x,hx,rfl⟩
        cases q : ω (.inr x) <;> simp [validBit,q] at *
    · rintro ⟨l,r⟩
      refine ⟨?_,?_⟩
      · rintro a ⟨e,he,rfl⟩
        simp [validBit,l e he]
      · rintro a ⟨x,hx,rfl⟩
        simp [validBit,r x hx]
  apply Bool.eq_iff_iff.mpr
  rw [right,List.all_eq_true]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro e he
      have p := Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2
      obtain ⟨x,hx,hX⟩ := List.any_eq_true.mp p.2
      have v := h x (of_decide_eq_true hX)
      by_cases raw : ω (.inl e)=true
      · have proposed : proposed S (fun e => ω (.inl e)) e=true :=
          Bool.and_eq_true_iff.mpr ⟨raw,p.1⟩
        have gone := swept_of_proposed proposed hx
        simp [remaining,gone] at v
      · cases hw : ω (.inl e) <;> simp_all
    · intro x hx
      have v := h x hx
      simp only [remaining,Bool.and_eq_true_iff,Bool.not_eq_true'] at v
      exact v.2.2
  · rintro ⟨l,r⟩ x hx
    have gone : swept S (fun e => ω (.inl e)) x=false := by
      cases q : swept S (fun e => ω (.inl e)) x with
      | false => rfl
      | true =>
        obtain ⟨e,_,h⟩ := List.any_eq_true.mp q
        have z := Bool.and_eq_true_iff.mp h
        have h0 := Bool.and_eq_true_iff.mp z.1
        have pe : e∈markedPositions S X := by
          apply List.mem_filter.mpr
          exact ⟨List.mem_finRange e,Bool.and_eq_true_iff.mpr ⟨h0.2,
            List.any_eq_true.mpr ⟨x,of_decide_eq_true z.2,decide_eq_true hx⟩⟩⟩
        have raw : ω (.inl e)=true := h0.1
        rw [l e pe] at raw
        cases raw
    simp [remaining,active x hx,gone,r x hx]

/-- Exact joint survival in a single round: one factor for each mark address
touching the observed set, even if it touches several of its vertices. -/
theorem joint_survival (S : State G) (X : List (Fin v)) (nd : X.Nodup)
    (active : ∀ x∈X, S.active x=true) (p : Address v m→Rat) :
    expectation p (addresses v m) (fun ω =>
      indicator (X.all (remaining S (fun e => ω (.inl e)) (fun x => ω (.inr x))))) =
      ((silence S X).map fun z => 1-p z.1).prod := by
  have e : (fun ω => indicator (X.all (remaining S (fun e => ω (.inl e)) (fun x => ω (.inr x))))) =
    (fun ω => indicator (takes (silence S X) ω)) :=
    funext fun ω => congrArg indicator (survives_iff S X active ω)
  rw [e,joint_event p _ _ (addresses_nodup v m) (silence_distinct S X nd) (fun {a} _ => address_mem a)]
  apply congrArg List.prod
  apply List.map_congr_left
  intro z hz
  have hb : z.2=false := by
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl
  rw [hb]
  rfl

end BHPT.Nibble
