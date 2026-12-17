module
public import BHPT.AtomCategoricalColors

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {α : Type} [DecidableEq α] {c : Nat}

abbrev ColorAddress (α : Type) (c : Nat) := α×Option (Fin c)

def colorPortAddresses (stock : α→ColorStock c) (a : α) : List (ColorAddress α c) :=
  (stock a).positivePalette.map (fun j => (a,j))

def colorTapeAddresses (stock : α→ColorStock c) (U : List α) : List (ColorAddress α c) :=
  U.flatMap (colorPortAddresses stock)

def colorTapeProb (stock : α→ColorStock c) (e : ColorAddress α c) : Rat :=
  stickProb (stock e.1).full (stock e.1).positivePalette e.2

omit [DecidableEq α] in
theorem color_addresses_one_port (stock : α→ColorStock c) (a : α)
    {e : ColorAddress α c} (h : e∈colorPortAddresses stock a) : e.1=a := by
  obtain ⟨x,_,eq⟩ := List.mem_map.mp h
  exact (congrArg Prod.fst eq).symm

omit [DecidableEq α] in
theorem color_port_addresses_nodup (stock : α→ColorStock c) (a : α) :
    (colorPortAddresses stock a).Nodup :=
  List.pairwise_map.mpr (((color_alphabet_nodup c).filter _).imp
    (fun h e => h (Prod.mk.inj e).2))

omit [DecidableEq α] in
theorem color_tape_addresses_nodup (stock : α→ColorStock c) (U : List α) (nd : U.Nodup) :
    (colorTapeAddresses stock U).Nodup := by
  apply List.pairwise_flatMap.mpr
  exact ⟨fun a _ => color_port_addresses_nodup stock a,
    nd.imp (fun {a b} h => by
      intro x hx y hy eq
      exact h ((color_addresses_one_port stock a hx).symm.trans
        ((congrArg Prod.fst eq).trans (color_addresses_one_port stock b hy))))⟩

omit [DecidableEq α] in
theorem color_tape_probability (stock : α→ColorStock c) (x : ColorAddress α c) :
    0≤colorTapeProb stock x ∧ colorTapeProb stock x≤1 :=
  stick_suffix_law (stock x.1).positivePalette (stock x.1).full
    (fun y _ => (color_lottery_valid (stock x.1)).1 y) x.2

def colorTapeTag (stock : α→ColorStock c) (state : α→VacancyState)
    (t : α×Fin c) : ReadTerm (ColorAddress α c) where
  addresses := colorPortAddresses stock t.1
  eval ω := (stock t.1).finiteTag (state t.1) t.2 (fun a => ω (t.1,a))
  reads _ _ eq := (stock t.1).finite_tag_reads _ _ _ _ (fun a ha =>
    eq _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

theorem color_tape_tag_mean (stock : α→ColorStock c) (state : α→VacancyState)
    (U : List α) (nd : U.Nodup) (t : α×Fin c) (mem : t.1∈U) :
    expectation (colorTapeProb stock) (colorTapeAddresses stock U) (colorTapeTag stock state t).eval=
      (stock t.1).byState (state t.1) (some t.2) := by
  have sub : colorPortAddresses stock t.1 ⊆ colorTapeAddresses stock U := fun a ha =>
    List.mem_flatMap.mpr ⟨t.1,mem,ha⟩
  rw [expectation_on_reads _ _ _ (color_port_addresses_nodup stock t.1) (color_tape_addresses_nodup stock U nd)
    sub _ (colorTapeTag stock state t).reads]
  unfold colorPortAddresses
  exact (expectation_embed (stock t.1).positivePalette (fun a => (t.1,a)) (colorTapeProb stock)
    (fun e => (Prod.mk.inj e).2) ((stock t.1).finiteTag (state t.1) t.2)).trans
    ((stock t.1).finite_tag_mean (state t.1) t.2)

/-- All post-matching colors are drawn from one shared actual tape.
The formula is conditional on the entire earlier state. -/
theorem color_tape_product (stock : α→ColorStock c) (state : α→VacancyState)
    (U : List α) (nd : U.Nodup) (R : List (α×Fin c)) (mem : ∀ t∈R,t.1∈U)
    (dist : (R.map Prod.fst).Nodup) :
    expectation (colorTapeProb stock) (colorTapeAddresses stock U)
      (productValue (R.map (colorTapeTag stock state)))=
      (R.map (fun t => (stock t.1).byState (state t.1) (some t.2))).prod := by
  rw [disjoint_product_many _ _ (color_tape_addresses_nodup stock U nd)]
  · rw [List.map_map]
    apply congrArg List.prod
    exact List.map_congr_left (fun x hx => color_tape_tag_mean stock state U nd x (mem x hx))
  · intro a ha
    obtain ⟨u,hu,used⟩ := List.mem_flatMap.mp ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact List.mem_flatMap.mpr ⟨t.1,mem t ht,used⟩
  · apply List.pairwise_map.mpr
    refine (List.pairwise_map.mp dist).imp ?_
    intro a b h e hb ha
    change e∈colorPortAddresses stock b.1 at hb
    change e∈colorPortAddresses stock a.1 at ha
    exact h ((color_addresses_one_port stock a.1 ha).symm.trans (color_addresses_one_port stock b.1 hb))

variable {v g : Nat}

/-- After fixing protection, actually sample all merge coins and
then all post-merge color coins. For pairwise separated resources,
the expectation of the realized product is the product of the
checked marginal color intensities. This keeps both the merge and
color randomizations, rather than treating a forecast as a sample. -/
theorem native_realized_inner_colors (B : NativeBank v g) (home : Fin g→Fin v→Prop)
    (names : B.named home) (n d : Nat) (s : Rat) (keep : NativePort v g→Bool)
    (stock : NativePort v g→ColorStock c)
    (U : List (NativePort v g)) (nd : U.Nodup) (R : List (NativePort v g×Fin c)) (mem : ∀ t∈R,t.1∈U)
    (distinct : (R.map Prod.fst).Nodup)
    (far : R.Pairwise fun u w => ¬PairWithin (hubIncidence home) (4*(n*(d+1))+2)
      (atomPair (literalPort u.1)) (atomPair (literalPort w.1))) :
    expectation (planProb s) (planAddresses (B.prepared n keep).colored.length n)
      (fun ω => expectation (colorTapeProb stock) (colorTapeAddresses stock U)
        (productValue (R.map (colorTapeTag stock (fun u => B.portState n d keep u ω)))))=
      (R.map (fun u => B.conditionalColor n d s keep u.1 (stock u.1) u.2)).prod := by
  have fact ω := color_tape_product stock (fun u => B.portState n d keep u ω) U nd R mem distinct
  have value (ω : PlanAddress (B.prepared n keep).colored.length→Bool) :
      (R.map (fun t => (stock t.1).byState (B.portState n d keep t.1 ω) (some t.2))).prod=
      productValue (R.map fun t => B.fiberColorRead n d keep t.1 (stock t.1) t.2) ω := by
    unfold productValue
    rw [List.map_map]
    rfl
  simp only [fact,value]
  exact inner_native_color_product B home names n d s keep stock R far

end BHPT.AtomPrep.PinMerge
