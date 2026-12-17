module
public import BHPT.TestSupport
public import BHPT.NibbleLocality
public import BHPT.NibbleRead

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem flatMap_length_bound (L : List α) (parts : α→List β) (B : Nat)
    (cap : ∀ x∈L,(parts x).length≤B) : (L.flatMap parts).length≤L.length*B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have one := cap a (List.mem_cons_self ..)
    have tail := ih (fun f hf => cap f (List.mem_cons_of_mem a hf))
    omega

theorem selected_support_unchanged (S : State G) (H K : Fin m→Bool) (e : Fin m) (g : AddOne H K e)
    (x : Fin v) (outside : x∉G.support e) (past : ∀ f∈removedSelection S H K,x∉G.support f) :
    (selected S H).filter (fun f => decide (x∈G.support f)) =
      (selected S K).filter (fun f => decide (x∈G.support f)) := by
  unfold selected
  rw [List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro f _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨hx,h⟩
    have hb : f∈selected S H := List.mem_filter.mpr ⟨List.mem_finRange _,h⟩
    have nk : f∈selected S K := by
      apply Classical.byContradiction
      intro hf
      have h' : f∈removedSelection S H K :=
        List.mem_filter.mpr ⟨hb,by simp [hf]⟩
      exact past f h' hx
    exact ⟨hx,(List.mem_filter.mp nk).2⟩
  · rintro ⟨hx,h⟩
    have ne : f≠e := fun q => outside (q ▸ hx)
    have nk : f∈selected S K := List.mem_filter.mpr ⟨List.mem_finRange _,h⟩
    exact ⟨hx,(List.mem_filter.mp (gained_only_added g S nk ne)).2⟩

/-- The changed edge and at most B old isolated edges account for every
new observed potential value. Drop coins affect only their own site. -/
theorem potential_away_edit (S : State G) (a : Address v m) (ω : Address v m→Bool)
    (B : Nat) (B1 : 1≤B) (rank : ∀ e,(G.support e).length≤B) :
    ∃ Y : List (Fin v),Y.length≤B+B*B ∧
      ∀ x∉Y,∀ f base ref,potential S x f base ref (put ω a false)=
        potential S x f base ref (put ω a true) := by
  let W₀ := put ω a false
  let W₁ := put ω a true
  have agree b (hb : b≠a) : W₀ b=W₁ b := by
    rw [show W₀ b=ω b from put_other false hb,show W₁ b=ω b from put_other true hb]
  have stable (x : Fin v) (hx : x∉readSites G a) :
      liveAfter S x W₀=liveAfter S x W₁ := remaining_unchanged S a W₀ W₁ agree hx
  cases a with
  | inr y =>
    refine ⟨[y],by simp; omega,?_⟩
    intro x hx f base ref
    have eq : (fun e : Fin m => W₀ (.inl e))=(fun e => W₁ (.inl e)) :=
      funext (fun e => agree (.inl e) (by simp))
    have sel : acceptedAt S x W₀=acceptedAt S x W₁ := by unfold acceptedAt; rw [eq]
    unfold potential
    rw [stable x hx,jump_selected,jump_selected,sel]
  | inl e =>
    let H := fun f : Fin m => W₀ (.inl f)
    let K := fun f : Fin m => W₁ (.inl f)
    have g : AddOne H K e := ⟨by simp [H,W₀],by simp [K,W₁],
      fun f hf => (agree (.inl f) (fun t => hf (Sum.inl.inj t))).symm⟩
    let Z := removedSelection S H K
    let Y := G.support e++Z.flatMap G.support
    have cap := flatMap_length_bound Z G.support B (fun f _ => rank f)
    have gone := lost_count g S
    have sizes := Nat.mul_le_mul_right B (Nat.le_trans gone (rank e))
    change Z.length*B≤B*B at sizes
    refine ⟨Y,?_,?_⟩
    · simp only [Y,List.length_append]
      have c := rank e
      omega
    · intro x hx f base ref
      have out : x∉G.support e := fun h => hx (List.mem_append_left _ h)
      have others u (hu : u∈Z) : x∉G.support u := fun q =>
        hx (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,hu,q⟩))
      have many := selected_support_unchanged S H K e g x out others
      unfold potential
      rw [stable x out,jump_selected,jump_selected]
      change (if liveAfter S x W₁ then ref else base+
        (((selected S H).filter (fun e => decide (x∈G.support e))).map (fun e => f e-base)).sum) =
        (if liveAfter S x W₁ then ref else base+
        (((selected S K).filter (fun e => decide (x∈G.support e))).map (fun e => f e-base)).sum)
      rw [many]

end BHPT.Nibble
