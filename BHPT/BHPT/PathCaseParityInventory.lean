module
public import BHPT.PathCaseParityOrient
public import BHPT.PathCaseHallMoments

@[expose] public section

/-! The three Stage-B orientation inventories are formed from the actual
remainder and trimmed parity masks. Two-parent rows omit both parents
automatically, and no independence of reads of a shared parent is asserted. -/

namespace BHPT.PathCase.ParityOrientation
open Coins SmallCore

variable {v g : Nat}
variable (L : LeafRoster v g) (H : Graph v)

theorem image_endpoints (p : RealLeafEdge v) :
    (p.image.low=p.parent ∧ p.image.high=p.tip) ∨
      (p.image.low=p.tip ∧ p.image.high=p.parent) := by
  unfold RealLeafEdge.image Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

theorem image_eq (p q : RealLeafEdge v) (eq : p.image=q.image) :
    (p.parent=q.parent ∧ p.tip=q.tip) ∨ (p.parent=q.tip ∧ p.tip=q.parent) := by
  have t := congrArg Edge.low eq
  have h := congrArg Edge.high eq
  rcases image_endpoints p with x | x <;> rcases image_endpoints q with y | y <;>
    rcases x with ⟨a,b⟩ <;> rcases y with ⟨c,d⟩ <;> rw [a,c] at t <;> rw [b,d] at h
  · exact .inl ⟨t,h⟩
  · exact .inr ⟨t,h⟩
  · exact .inr ⟨h,t⟩
  · exact .inl ⟨h,t⟩

def Raw (x : Fin v) (a : Fin L.count) : Prop :=
  L.allowed (L.guest a) x = true ∧
    ∃ d : L.parent a ≠ x, Edge.ofDistinct (L.parent a) x d ∈ H.edges

noncomputable instance : DecidableRel (Raw L H) := fun _ _ => Classical.propDecidable _

noncomputable def arrow {x : Fin v} {a : Fin L.count} (h : Raw L H x a) : RealLeafEdge v :=
  ⟨L.parent a,x,Classical.choose h.2⟩

@[simp] theorem arrow_parent {x : Fin v} {a : Fin L.count} (h : Raw L H x a) :
    (arrow L H h).parent = L.parent a := rfl

@[simp] theorem arrow_tip {x : Fin v} {a : Fin L.count} (h : Raw L H x a) :
    (arrow L H h).tip = x := rfl

theorem arrow_mem {x : Fin v} {a : Fin L.count} (h : Raw L H x a) :
    (arrow L H h).image ∈ H.edges := Classical.choose_spec h.2

theorem permitted_of_arrow {x : Fin v} {a : Fin L.count} (h : Raw L H x a)
    (ω : Edge v → Bool) :
    L.permissible H ω x a ↔ ω (arrow L H h).image=(bit (arrow L H h)).2 := by
  rw [follows]
  constructor
  · rintro ⟨_,e,he,tail,head⟩
    have e' : e=(arrow L H h).image := by
      cases k : ω e
      · have l : e.high=L.parent a := by simpa [orientedTail,k] using tail
        have r : e.low=x := by simpa [orientedHead,k] using head
        unfold RealLeafEdge.image
        change e=Edge.ofDistinct (L.parent a) x _
        simpa only [l,r] using (Edge.canonical_high_low e).symm
      · have l : e.low=L.parent a := by simpa [orientedTail,k] using tail
        have r : e.high=x := by simpa [orientedHead,k] using head
        unfold RealLeafEdge.image
        change e=Edge.ofDistinct (L.parent a) x _
        simpa only [l,r] using (Edge.canonical_low_high e).symm
    rw [←e']
    exact ⟨tail,head⟩
  · intro orient
    exact ⟨h.1,(arrow L H h).image,arrow_mem L H h,orient⟩

theorem raw_of_permitted {x : Fin v} {a : Fin L.count} {ω : Edge v → Bool}
    (ha : L.permissible H ω x a) : Raw L H x a := by
  obtain ⟨allowed,e,mem,tail,head⟩ := ha
  cases t : ω e
  · have a : e.high=L.parent a := by simpa [orientedTail,t] using tail
    have b : e.low=x := by simpa [orientedHead,t] using head
    refine ⟨allowed,by rw [←a,←b]; exact e.low_ne_high.symm,?_⟩
    simpa only [←a,←b,Edge.canonical_high_low] using mem
  · have a : e.low=L.parent a := by simpa [orientedTail,t] using tail
    have b : e.high=x := by simpa [orientedHead,t] using head
    refine ⟨allowed,by rw [←a,←b]; exact e.low_ne_high,?_⟩
    simpa only [←a,←b,Edge.canonical_low_high] using mem

/-! Each row retains its original indexing IDs. Attaching proofs is
just an implementation detail of the legal deterministic prelist. -/

noncomputable def heads (x : Fin v) : List (Fin L.count) :=
  (List.finRange L.count).filter (fun a => decide (Raw L H x a))

noncomputable def tips (a : Fin L.count) : List (Fin v) :=
  (List.finRange v).filter (fun x => decide (Raw L H x a))

noncomputable def joints (a b : Fin L.count) : List (Fin v) :=
  (List.finRange v).filter (fun x => decide (Raw L H x a ∧ Raw L H x b))

@[simp] theorem mem_heads {x : Fin v} {a : Fin L.count} : a∈heads L H x ↔ Raw L H x a := by
  simp [heads]
@[simp] theorem mem_tips {x : Fin v} {a : Fin L.count} : x∈tips L H a ↔ Raw L H x a := by
  simp [tips]
@[simp] theorem mem_joints {x : Fin v} {a b : Fin L.count} :
    x∈joints L H a b ↔ Raw L H x a ∧ Raw L H x b := by simp [joints]

noncomputable def headInventory (x : Fin v) : List (List (RealLeafEdge v)) :=
  (heads L H x).attach.map fun a => [arrow L H ((mem_heads L H).mp a.property)]

noncomputable def tipInventory (a : Fin L.count) : List (List (RealLeafEdge v)) :=
  (tips L H a).attach.map fun x => [arrow L H ((mem_tips L H).mp x.property)]

noncomputable def jointInventory (a b : Fin L.count) : List (List (RealLeafEdge v)) :=
  (joints L H a b).attach.map fun x =>
    let h := (mem_joints L H).mp x.property
    [arrow L H h.1,arrow L H h.2]

private theorem filtered_attach_length (P : List α) (f : {a // a∈P} → Bool) {p : α→Prop} [DecidablePred p]
    (fit : ∀ x : {a // a∈P}, f x = true ↔ p x.val) :
    (P.attach.filter f).length = (P.filter fun x => decide (p x)).length := by
  have e : f = fun x : {a // a∈P} => decide (p x.val) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [fit,decide_eq_true_eq]
  rw [e]
  have h := congrArg (fun W => (W.filter (fun x => decide (p x))).length)
    (List.attach_map_subtype_val P)
  rw [List.filter_map,List.length_map] at h
  exact h

private theorem hasBit (ω : Edge v→Bool) (p : RealLeafEdge v) :
    takes ([p].map bit) ω=true ↔ ω p.image=(bit p).2 := by
  rw [checks,follows]
  simp

private theorem hasBoth (ω : Edge v→Bool) (p q : RealLeafEdge v) :
    takes ([p,q].map bit) ω=true ↔ ω p.image=(bit p).2 ∧ ω q.image=(bit q).2 := by
  rw [checks,follows,follows]
  simp

theorem head_count (ω : Edge v→Bool) (x : Fin v) :
    (orientedRecords ω (headInventory L H x)).length =
      (Hall.neighbors (L.permissible H ω) [x] (List.finRange L.count)).length := by
  unfold orientedRecords headInventory
  simp only [List.filter_map,List.length_map,Function.comp_def]
  rw [filtered_attach_length (heads L H x) _ (p := fun a => L.permissible H ω x a)
    (fun a => (hasBit ω _).trans (permitted_of_arrow L H ((mem_heads L H).mp a.property) ω).symm)]
  apply congrArg List.length
  unfold heads Hall.neighbors
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  simp only [List.any_cons,List.any_nil,Bool.or_false]
  by_cases h : L.permissible H ω x a
  · simp [h,raw_of_permitted L H h]
  · simp [h]

theorem tip_count (ω : Edge v→Bool) (a : Fin L.count) :
    (orientedRecords ω (tipInventory L H a)).length =
      (Hall.neighbors (fun a x => L.permissible H ω x a) [a] (List.finRange v)).length := by
  unfold orientedRecords tipInventory
  simp only [List.filter_map,List.length_map,Function.comp_def]
  rw [filtered_attach_length (tips L H a) _ (p := fun x => L.permissible H ω x a)
    (fun x => (hasBit ω _).trans (permitted_of_arrow L H ((mem_tips L H).mp x.property) ω).symm)]
  apply congrArg List.length
  unfold tips Hall.neighbors
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  simp only [List.any_cons,List.any_nil,Bool.or_false]
  by_cases h : L.permissible H ω x a
  · simp [h,raw_of_permitted L H h]
  · simp [h]

theorem joint_count (ω : Edge v→Bool) (a b : Fin L.count) :
    (orientedRecords ω (jointInventory L H a b)).length =
      ((List.finRange v).filter fun x => decide (L.permissible H ω x a ∧ L.permissible H ω x b)).length := by
  classical
  unfold orientedRecords jointInventory
  simp only [List.filter_map,List.length_map,Function.comp_def]
  rw [filtered_attach_length (joints L H a b) _ (p := fun x => L.permissible H ω x a ∧ L.permissible H ω x b) (fun x => by
    let h := (mem_joints L H).mp x.property
    exact (hasBoth _ _ _).trans (and_congr
      (permitted_of_arrow L H h.1 ω).symm (permitted_of_arrow L H h.2 ω).symm))]
  apply congrArg List.length
  unfold joints
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h : L.permissible H ω x a ∧ L.permissible H ω x b
  · simp [h,raw_of_permitted L H h.1,raw_of_permitted L H h.2]
  · simp [h]

theorem joint_distinct (a b : Fin L.count) (apart : L.apart a b)
    (A : List (RealLeafEdge v)) (mem : A∈jointInventory L H a b) :
    (A.map RealLeafEdge.image).Nodup := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  let h := (mem_joints L H).mp x.property
  have diff : (arrow L H h.1).image≠(arrow L H h.2).image := by
    intro u
    rcases image_eq _ _ u with q | q
    · exact apart.2 q.1
    · exact (arrow L H h.1).ne q.1
  simp [diff]

/-- Distinct targets of a two-parent test never read the same
physical address, even when an attempted equality reverses endpoints. -/
theorem joint_cross_distinct {x y : Fin v} (neq : x≠y)
    {a b : Fin L.count} (Xa : Raw L H x a) (Xb : Raw L H x b)
    (Ya : Raw L H y a) (Yb : Raw L H y b) :
    ∀ e∈[(arrow L H Xa).image,(arrow L H Xb).image],
      e∉[(arrow L H Ya).image,(arrow L H Yb).image] := by
  intro e he ey
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he ey
  rcases he with a'|b' <;> rcases ey with c'|d'
  · rcases image_eq _ _ (a'.symm.trans c') with h|h
    · exact neq h.2
    · exact (arrow L H Ya).ne h.1
  · rcases image_eq _ _ (a'.symm.trans d') with h|h
    · exact neq h.2
    · exact (arrow L H Ya).ne h.1
  · rcases image_eq _ _ (b'.symm.trans c') with h|h
    · exact neq h.2
    · exact (arrow L H Yb).ne h.1
  · rcases image_eq _ _ (b'.symm.trans d') with h|h
    · exact neq h.2
    · exact (arrow L H Yb).ne h.1

end BHPT.PathCase.ParityOrientation
