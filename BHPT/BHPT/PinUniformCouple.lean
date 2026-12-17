module
public import BHPT.PinUniformSample

@[expose] public section

namespace BHPT.AtomPrep.PinSample

open Coins Nibble
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem uniform_mono {A : List α} {n : Nat} (nd : A.Nodup) (fit : n≤A.length)
    {f g : List α→Rat} (h : ∀ X,X.length=n→X.Nodup→X ⊆ A→f X≤g X) :
    takeMean A n f≤takeMean A n g := by
  induction n generalizing A f g with
  | zero => exact h [] rfl (by simp) (by simp)
  | succ n ih =>
    have a : 0<A.length := by omega
    have al := List.ne_nil_of_length_pos a
    rw [prefix_round _ _ _ al,prefix_round _ _ _ al]
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr a)))
    apply rat_sum_map_le
    intro x xa
    apply ih (nd.erase _) (by rw [List.length_erase_of_mem xa]; omega)
    intro Q len qN qS
    exact h (x::Q) (by simp [len]) (List.nodup_cons.mpr ⟨fun z => nd.not_mem_erase (qS z),qN⟩)
      (fun y Y => (List.mem_cons.mp Y).elim (fun q => q.symm ▸ xa)
        (fun q => List.mem_of_mem_erase (qS q)))

theorem uniform_perm {A B : List α} (h : A.Perm B) (n : Nat) (f : List α→Rat) :
    takeMean A n f=takeMean B n f := by
  induction n generalizing A B f with
  | zero => rfl
  | succ n ih =>
    cases A with
    | nil =>
      have e := h.nil_eq
      subst B
      rfl
    | cons a A =>
      have an : a::A≠[] := by simp
      have bn : B≠[] := fun e => by rw [e] at h; exact an h.eq_nil
      rw [prefix_round _ _ _ an,prefix_round _ _ _ bn]
      rw [List.map_congr_left (fun x _ => ih (h.erase x) (fun Q => f (x::Q))),rat_sum_perm h,h.length_eq]

theorem map_erase_injective (A : List α) (f : α→β) (inj : ∀ {x y},f x=f y→x=y) (x : α) :
    (A.erase x).map f=(A.map f).erase (f x) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    by_cases e : a=x
    · subst a
      simp only [List.erase_cons_head,List.map_cons]
    · have ey : f a≠f x := fun h => e (inj h)
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using e),List.map_cons,List.map_cons,
        List.erase_cons_tail (by simpa only [beq_iff_eq] using ey),ih]

theorem uniform_map (A : List α) (n : Nat) (f : α→β) (inj : ∀ {x y},f x=f y→x=y)
    (g : List β→Rat) :
    takeMean (A.map f) n g=takeMean A n (g ∘ List.map f) := by
  induction n generalizing A g with
  | zero => rfl
  | succ n ih =>
    cases A with
    | nil => rfl
    | cons a A =>
      have an : a::A≠[] := by simp
      have bn : (a::A).map f≠[] := by simp
      rw [prefix_round _ _ _ an,prefix_round _ _ _ bn,List.length_map,List.map_map]
      apply congrArg ((((a::A).length:Rat)⁻¹)*·)
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      change takeMean (((a::A).map f).erase (f x)) n (fun Q => g (f x::Q))=
        takeMean ((a::A).erase x) n (fun Q => g ((x::Q).map f))
      rw [←map_erase_injective _ _ inj]
      exact ih ((a::A).erase x) (fun Q => g (f x::Q))

def exchange (u v x : α) : α := if x=u then v else if x=v then u else x

theorem exchange_left (u v : α) : exchange u v u=v := by unfold exchange; rw [ite_eq_left rfl]

theorem exchange_right (u v : α) : exchange u v v=u := by
  by_cases e : v=u
  · subst v; exact exchange_left _ _
  · unfold exchange; rw [ite_eq_right e,ite_eq_left rfl]

theorem exchange_fixed {u v x : α} (hu : x≠u) (hv : x≠v) : exchange u v x=x := by
  unfold exchange
  rw [ite_eq_right hu,ite_eq_right hv]

theorem exchange_twice (u v x : α) : exchange u v (exchange u v x)=x := by
  by_cases e : x=u
  · subst x; rw [exchange_left,exchange_right]
  · by_cases q : x=v
    · subst x; rw [exchange_right,exchange_left]
    · rw [exchange_fixed e q,exchange_fixed e q]

theorem exchange_inj (u v : α) {x y : α} (h : exchange u v x=exchange u v y) : x=y := by
  simpa only [exchange_twice] using congrArg (exchange u v) h

theorem exchange_in_list {A : List α} {u v x : α} (hu : u∈A) (hv : v∈A) (hx : x∈A) :
    exchange u v x∈A := by
  by_cases e : x=u
  · subst x; rw [exchange_left]; exact hv
  · by_cases a : x=v
    · subst x; rw [exchange_right]; exact hu
    · rw [exchange_fixed e a]; exact hx

theorem exchange_palette {A : List α} (nd : A.Nodup) {u v : α} (hu : u∈A) (hv : v∈A) :
    ((A.erase u).map (exchange u v)).Perm (A.erase v) := by
  have nodup : ((A.erase u).map (exchange u v)).Nodup :=
    List.pairwise_map.mpr ((nd.erase u).imp (fun ne h => ne (exchange_inj _ _ h)))
  apply (List.perm_ext_iff_of_nodup nodup (nd.erase v)).mpr
  intro a
  constructor
  · rintro h
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp h
    have ne : exchange u v b≠v := fun k => nd.not_mem_erase
      (exchange_inj u v (k.trans (exchange_left u v).symm) ▸ bm)
    exact (List.mem_erase_of_ne ne).mpr (exchange_in_list hu hv (List.mem_of_mem_erase bm))
  · intro aV
    let b := exchange u v a
    have ne : b≠u := fun e => nd.not_mem_erase
      (exchange_inj u v (e.trans (exchange_right u v).symm) ▸ aV)
    exact List.mem_map.mpr ⟨b,(List.mem_erase_of_ne ne).mpr
      (exchange_in_list hu hv (List.mem_of_mem_erase aV)),exchange_twice _ _ _⟩

/-- Conditioning the current uniform pin on either selected site
gives suffix experiments coupled by one actual label transposition. -/
theorem uniform_suffix_exchange {A : List α} (nd : A.Nodup) {u v : α}
    (hu : u∈A) (hv : v∈A) (r : Nat) (F : List α→Rat) :
    takeMean (A.erase v) r F=takeMean (A.erase u) r (fun L => F (L.map (exchange u v))) := by
  rw [←uniform_perm (exchange_palette nd hu hv)]
  exact uniform_map (A.erase u) r (exchange u v) (exchange_inj u v) F

end BHPT.AtomPrep.PinSample
