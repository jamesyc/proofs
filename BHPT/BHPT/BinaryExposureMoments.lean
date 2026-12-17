module
public import BHPT.TerminalMoments
public import BHPT.OrientationStability

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins
variable {v g : Nat}

def directed (e : Edge v) (b : Bool) : Directed v :=
  if b then (e.low,e.high) else (e.high,e.low)

theorem directed_names (e : Edge v) (b : Bool) : Orientation.name (directed e b)=e.val := by
  have h : e.low.val≤e.high.val := Nat.le_of_lt e.property
  cases b
  · change Orientation.name (e.low,e.high).swap=e.val
    rw [Orientation.name_swap]
    simp [Orientation.name,h]
    rfl
  · change Orientation.name (e.low,e.high)=e.val
    simp [Orientation.name,h]
    rfl

theorem directed_loopless (e : Edge v) (b : Bool) :
    (directed e b).1≠(directed e b).2 := by
  cases b
  · exact e.low_ne_high.symm
  · exact e.low_ne_high

def sampleArcs (R : Graph v) (ω : Address v g→Bool) : List (Directed v) :=
  R.edges.map fun e => directed e (ω (.inl e))

theorem sample_names (R : Graph v) (ω : Address v g→Bool) :
    ((sampleArcs R ω).map Orientation.name)=R.edges.map Subtype.val := by
  unfold sampleArcs
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  exact directed_names e (ω (.inl e))

theorem sample_names_nd (R : Graph v) (ω : Address v g→Bool) :
    ((sampleArcs R ω).map Orientation.name).Nodup := by
  rw [sample_names]
  exact nodup_key_of_injective_on R.edges Subtype.val R.nodup (fun _ _ h => Subtype.ext h)

theorem sample_arcs_nd (R : Graph v) (ω : Address v g→Bool) :
    (sampleArcs R ω).Nodup := by
  exact List.Pairwise.of_map Orientation.name (fun _ _ h e => h (congrArg Orientation.name e)) (sample_names_nd R ω)

def Term.slotBits (t : Term v g) : List (Address v g×Bool) := [(.inr (t.guest,t.tip),false)]
def Term.dirBits (t : Term v g) : List (Address v g×Bool) := [(.inl t.edge,t.sense)]

/-- A physical-edge directional test may be prepared for either direction
before sampling the orientation. Its score reads only the unreserved
slot bits. This makes the same certified value available after flips. -/
theorem directional_mass_mean (edgeProb : Edge v→Rat) (ρ : Rat)
    (L : List (Address v g)) (Lnd : L.Nodup) (t : Term v g)
    (support : t.slotBits.map Prod.fst⊆L) (_hr : t.dirProb edgeProb≠0) (hu : 1-ρ≠0) :
    expectation (law edgeProb ρ) L
      (fun ω => t.normalized edgeProb ρ*indicator (takes t.slotBits ω))=
        t.nativeMass/t.dirProb edgeProb := by
  rw [exp_scale,joint_event _ L _ Lnd (by simp [Term.slotBits]) support]
  simp only [Term.slotBits,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,law,prescribedWeight,Rat.mul_one]
  change t.nativeMass/(t.dirProb edgeProb*(1-ρ))*(1-ρ)=_
  rw [Rat.div_def,Rat.inv_mul_rev,Rat.div_def]
  have e := Rat.inv_mul_cancel _ hu
  grind

/-- In the unreserved arm of a slot condition, only its incoming
orientations remain random. The weighted mean is native mass divided by
the unreserved probability, with no conditioning on any other slot. -/
theorem slot_mass_mean (edgeProb : Edge v→Rat) (ρ : Rat)
    (L : List (Address v g)) (Lnd : L.Nodup) (t : Term v g)
    (support : t.dirBits.map Prod.fst⊆L) (hr : t.dirProb edgeProb≠0) (_hu : 1-ρ≠0) :
    expectation (law edgeProb ρ) L
      (fun ω => t.normalized edgeProb ρ*indicator (takes t.dirBits ω))=
        t.nativeMass/(1-ρ) := by
  rw [exp_scale,joint_event _ L _ Lnd (by simp [Term.dirBits]) support]
  simp only [Term.dirBits,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,law,Rat.mul_one]
  change t.nativeMass/(t.dirProb edgeProb*(1-ρ))*t.dirProb edgeProb=_
  rw [Rat.div_def,Rat.inv_mul_rev,Rat.div_def]
  have e := Rat.inv_mul_cancel _ hr
  grind

/-- For the ratio used to orient a physical edge, closeness of the
undirected row sum to one immediately controls the directional error. -/
theorem orientation_ratio_error (b c δ : Rat) (b0 : 0≤b) (c0 : 0≤c) (p : 0<b+c)
    (lo : 1-δ≤b+c) (hi : b+c≤1+δ) :
    -(δ)≤b/(b+c)-b ∧ b/(b+c)-b≤δ := by
  let r := b/(b+c)
  have r0 : 0≤r := Rat.mul_nonneg b0 (Rat.le_of_lt (Rat.inv_pos.mpr p))
  have take : r*(b+c)=b := Rat.div_mul_cancel (Rat.ne_of_gt p)
  have r1 : r≤1 := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [take,Rat.one_mul]
    grind
  have d0 : 0≤δ := by grind
  have up := Rat.mul_le_mul_of_nonneg_left (show 1-(b+c)≤δ by grind) r0
  have dn := Rat.mul_le_mul_of_nonneg_left (show -δ≤1-(b+c) by grind) r0
  have mi := Rat.mul_le_mul_of_nonneg_right r1 d0
  change -δ≤r-b ∧ r-b≤δ
  exact ⟨by grind,by grind⟩

theorem two_path_mean (edgeProb : Edge v→Rat) (ρ : Rat) (L : List (Address v g)) (Lnd : L.Nodup)
    (e f : Edge v) (ne : e≠f) (a b : Bool) (he : Sum.inl e∈L) (hf : Sum.inl f∈L) :
    expectation (law edgeProb ρ) L (fun ω =>
      indicator (takes [(Sum.inl e,a),(Sum.inl f,b)] ω)) =
      prescribedWeight (edgeProb e) (some a)*prescribedWeight (edgeProb f) (some b) := by
  rw [joint_event _ L _ Lnd (by simp [ne]) (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption)]
  simp [law]

end BHPT.TerminalMoments
