module
public import BHPT.Coins

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

def matching : List (α×Bool) → α → Option Bool
  | [], _ => none
  | (a,b)::W, x => if a=x then some b else matching W x

theorem matching_mem (W : List (α×Bool)) {x : α} {b : Bool} (nd : (W.map Prod.fst).Nodup) :
    matching W x=some b ↔ (x,b)∈W := by
  induction W with
  | nil => simp [matching]
  | cons a W ih =>
    rcases a with ⟨k,c⟩
    have hn : k∉W.map Prod.fst := (List.nodup_cons.mp nd).1
    have ht : (W.map Prod.fst).Nodup := (List.nodup_cons.mp nd).2
    by_cases e : k=x
    · subst x
      have hn' : (k,b)∉W := fun h => hn (List.mem_map.mpr ⟨(k,b),h,rfl⟩)
      simp [matching,hn',eq_comm]
    · simp [matching,e,ih ht,Ne.symm e]

theorem matching_has_address (W : List (α×Bool)) {x : α} (nd : (W.map Prod.fst).Nodup) :
    (matching W x).isSome=true ↔ x∈W.map Prod.fst := by
  cases h : matching W x with
  | none =>
    constructor
    · simp
    · intro hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      have r := (matching_mem W nd).mpr (show (p.1,p.2)∈W from hp)
      rw [h] at r
      cases r
  | some b =>
    constructor
    · intro _
      exact List.mem_map.mpr ⟨(x,b),(matching_mem W nd).mp h,rfl⟩
    · simp

def takes (W : List (α×Bool)) (ω : α→Bool) : Bool :=
  W.all (fun p => validBit (some p.2) (ω p.1))

theorem takes_conforms (W : List (α×Bool)) (L : List α) (nd : (W.map Prod.fst).Nodup)
    (sub : W.map Prod.fst ⊆ L) (ω : α→Bool) :
    takes W ω = conforms (matching W) L ω := by
  apply Bool.eq_iff_iff.mpr
  simp only [takes,conforms,List.all_eq_true]
  constructor
  · intro h a _
    cases hb : matching W a with
    | none => rfl
    | some b =>
      exact h (a,b) ((matching_mem W nd).mp hb)
  · intro h p hp
    have atA := h p.1 (sub (List.mem_map.mpr ⟨p,hp,rfl⟩))
    rw [(matching_mem W nd).mpr (show (p.1,p.2)∈W from hp)] at atA
    exact atA

omit [DecidableEq α] in
theorem prod_map_append (L R : List α) (f : α→Rat) :
    ((L++R).map f).prod=(L.map f).prod*(R.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.cons_append,List.map_cons,List.prod_cons,ih,Rat.mul_assoc]

omit [DecidableEq α] in
theorem prod_map_perm {L R : List α} (perm : L.Perm R) (f : α→Rat) :
    (L.map f).prod=(R.map f).prod := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b L => simp only [List.map_cons,List.prod_cons]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

omit [DecidableEq α] in
theorem prod_map_one {L : List α} (f : α→Rat) (h : ∀ x∈L, f x=1) : (L.map f).prod=1 := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [h a (by simp),ih (fun x hx => h x (by simp [hx]))]

/-- Marginalizing out every unlisted coin gives the product over precisely
the requested distinct addresses. This permits common coins in multiple
tests without falsely assuming independence of the tests themselves. -/
theorem joint_event (p : α→Rat) (L : List α) (W : List (α×Bool))
    (nd : L.Nodup) (wNd : (W.map Prod.fst).Nodup) (subset : W.map Prod.fst ⊆ L) :
    expectation p L (fun ω => indicator (takes W ω)) =
      (W.map fun z => prescribedWeight (p z.1) (some z.2)).prod := by
  have e : (fun ω => indicator (takes W ω)) =
      (fun ω => indicator (conforms (matching W) L ω)) :=
    funext (fun ω => congrArg indicator (takes_conforms W L wNd subset ω))
  rw [e,product_event p L nd (matching W)]
  let g x := prescribedWeight (p x) (matching W x)
  let f x := (matching W x).isSome
  have split := List.filter_append_perm f L
  have eq := prod_map_perm split g
  rw [prod_map_append] at eq
  have unit := prod_map_one (L := L.filter fun x => !f x) g (fun x hx => by
    have h := (List.mem_filter.mp hx).2
    cases eqx : matching W x with
    | none => simp [g,prescribedWeight,eqx]
    | some b => simp [f,eqx] at h)
  rw [unit,Rat.mul_one] at eq
  have projected : (L.filter f).Perm (W.map Prod.fst) :=
    (List.perm_ext_iff_of_nodup (nd.filter f) wNd).mpr
      (fun x => ⟨fun h => (matching_has_address W wNd).mp (List.mem_filter.mp h).2,
        fun h => List.mem_filter.mpr ⟨subset h,(matching_has_address W wNd).mpr h⟩⟩)
  have final : ((W.map Prod.fst).map g).prod =
      (W.map fun z => prescribedWeight (p z.1) (some z.2)).prod := by
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro z hz
    change prescribedWeight (p z.1) (matching W z.1)=_
    rw [(matching_mem W wNd).mpr (show (z.1,z.2)∈W from hz)]
  exact eq.symm.trans ((prod_map_perm projected g).trans final)

end BHPT.Coins
