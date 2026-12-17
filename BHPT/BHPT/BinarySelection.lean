module
public import BHPT.BinaryModel

@[expose] public section

namespace BHPT.Binary

variable {I : Instance v g} {B : Budget I}

private theorem taken_tail (R : List (Switch v g)) (ok : Good B R) (y : Fin v) :
    load (R.map Switch.witness) Ticket.tail y = load (R.map Switch.task) Ticket.tail y := by
  simp only [load,count,List.filter_map,List.length_map,Function.comp_def]
  apply congrArg List.length
  apply List.filter_congr
  intro s hs
  have h := (I.mem_witnesses.mp (ok.supported s hs)).2.1
  rw [h]

private theorem load_sublist [DecidableEq β] {L R : List α} (sub : List.Sublist L R)
    (key : α → β) (x : β) : load L key x ≤ load R key x :=
  (sub.filter _).length_le

/-- At every prefix, choose an untouched same-tail witness satisfying
both spare masks and both flexible-load caps. -/
theorem exists_available (R : List (Switch v g)) (ok : Good B R)
    (done : List.Sublist (R.map Switch.task) I.tasks) {t : Ticket v g} (ht : t∈I.tasks) :
    ∃ w, Available B R t w := by
  classical
  let W := I.witnesses t
  let f0 : Ticket v g → Bool := fun w => decide (w∈R.map Switch.witness)
  let f1 : Ticket v g → Bool := fun w => decide ((t.guest,w.tip)∈slots R)
  let f2 : Ticket v g → Bool := fun w => decide ((w.guest,t.tip)∈slots R)
  let f3 : Ticket v g → Bool := fun w => decide (B.flexible ≤ paidGuests R w.guest)
  let f4 : Ticket v g → Bool := fun w => decide (B.flexible ≤ paidTips R w.tip)
  have ndW : W.Nodup := I.witnesses_nodup t
  have retiredBound : count W f0 ≤ B.forced := by
    have hsub : W.filter f0 ⊆ (R.map Switch.witness).filter (fun w => decide (w.tail=t.tail)) := by
      intro w hw
      have h := List.mem_filter.mp hw
      have e := (I.mem_witnesses.mp h.1).2.1
      exact List.mem_filter.mpr ⟨of_decide_eq_true h.2,decide_eq_true e⟩
    have nd : (W.filter f0).Nodup := ndW.filter _
    have h₁ := nd.length_le_of_subset hsub
    have h₂ := load_sublist done Ticket.tail t.tail
    have h₃ := B.tailLoad t.tail
    calc
      count W f0 ≤ load (R.map Switch.witness) Ticket.tail t.tail := h₁
      _ = load (R.map Switch.task) Ticket.tail t.tail := taken_tail R ok t.tail
      _ ≤ B.forced := Nat.le_trans h₂ h₃
  have gslotBound : count W f1 ≤ B.flexible+B.forced := by
    let target := (slots R).filter (fun s => decide (s.1=t.guest))
    have h₁ : (W.filter f1).length ≤ target.length :=
      injective_image_le _ _ (fun w => (t.guest,w.tip)) (ndW.filter _)
        (fun ha hb e => I.witness_tip_inj (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
          (congrArg Prod.snd e))
        (fun w hw => List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp hw).2,by simp⟩)
    have h₂ := ok.guestCap t.guest
    have h₃ := Nat.le_trans (load_sublist done Ticket.guest t.guest) (B.guestLoad t.guest)
    change (W.filter f1).length ≤ _
    change (W.filter f1).length ≤ paidGuests R t.guest at h₁
    change forcedGuests R t.guest ≤ B.forced at h₃
    omega
  have xslotBound : count W f2 ≤ B.flexible+B.forced := by
    let target := (slots R).filter (fun s => decide (s.2=t.tip))
    have h₁ : (W.filter f2).length ≤ target.length :=
      injective_image_le _ _ (fun w => (w.guest,t.tip)) (ndW.filter _)
        (fun ha hb e => I.witness_guest_inj (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
          (congrArg Prod.fst e))
        (fun w hw => List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp hw).2,by simp⟩)
    have h₂ := ok.tipCap t.tip
    have h₃ := Nat.le_trans (load_sublist done Ticket.tip t.tip) (B.tipLoad t.tip)
    change (W.filter f2).length ≤ _
    change (W.filter f2).length ≤ paidTips R t.tip at h₁
    change forcedTips R t.tip ≤ B.forced at h₃
    omega
  have takenLength : R.length ≤ I.tasks.length := by
    simpa only [List.length_map] using done.length_le
  have sat : (slots R).length < B.flexible*(B.saturated+1) := by
    rw [slots_length]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 takenLength) B.saturation
  have gcapBound : count W f3 ≤ B.saturated := by
    have hg : (W.map Ticket.guest).Nodup :=
      nodup_key_of_injective_on W Ticket.guest ndW (fun ha hb e => I.witness_guest_inj ha hb e)
    have h := heavy_load_count (slots R) Prod.fst (W.map Ticket.guest) hg B.flexible B.saturated sat
    calc
      count W f3 =
          count (W.map Ticket.guest) (fun k => decide (B.flexible ≤ load (slots R) Prod.fst k)) := by
        simp only [count,List.filter_map,List.length_map]
        apply congrArg List.length
        apply List.filter_congr
        intro w _
        apply Bool.eq_iff_iff.mpr
        simp [f3,paidGuests] <;> exact ⟨of_decide_eq_true,decide_eq_true⟩
      _ ≤ _ := h
  have xcapBound : count W f4 ≤ B.saturated := by
    have hx : (W.map Ticket.tip).Nodup :=
      nodup_key_of_injective_on W Ticket.tip ndW (fun ha hb e => I.witness_tip_inj ha hb e)
    have h := heavy_load_count (slots R) Prod.snd (W.map Ticket.tip) hx B.flexible B.saturated sat
    calc
      count W f4 =
          count (W.map Ticket.tip) (fun k => decide (B.flexible ≤ load (slots R) Prod.snd k)) := by
        simp only [count,List.filter_map,List.length_map]
        apply congrArg List.length
        apply List.filter_congr
        intro w _
        apply Bool.eq_iff_iff.mpr
        simp [f4,paidTips] <;> exact ⟨of_decide_eq_true,decide_eq_true⟩
      _ ≤ _ := h
  let bad : Ticket v g → Bool := fun w => f0 w || (f1 w || (f2 w || (f3 w || f4 w)))
  have hc : count W bad ≤ 3*B.forced+2*B.flexible+2*B.saturated := by
    have h₁ := count_or_le W f0 (fun w => f1 w || (f2 w || (f3 w || f4 w)))
    have h₂ := count_or_le W f1 (fun w => f2 w || (f3 w || f4 w))
    have h₃ := count_or_le W f2 (fun w => f3 w || f4 w)
    have h₄ := count_or_le W f3 f4
    unfold bad
    omega
  obtain ⟨w,hw,hn⟩ := uncounted_exists W bad (Nat.lt_of_le_of_lt hc (B.many t ht))
  simp only [bad,Bool.or_eq_false_iff,f0,f1,f2,f3,f4,decide_eq_false_iff_not] at hn
  exact ⟨w,hw,hn.1,hn.2.1,hn.2.2.1,Nat.lt_of_not_ge hn.2.2.2.1,Nat.lt_of_not_ge hn.2.2.2.2⟩

theorem build_plan (B : Budget I) (T : List (Ticket v g)) (sub : List.Sublist T I.tasks) :
    ∃ R : List (Switch v g), Good B R ∧ R.map Switch.task = T := by
  induction T with
  | nil => exact ⟨[],Good.empty _,rfl⟩
  | cons t T ih =>
    have tailSub := (List.sublist_cons_self t T).trans sub
    obtain ⟨R,ok,eq⟩ := ih tailSub
    obtain ⟨w,fresh⟩ := exists_available R ok (eq.symm ▸ tailSub) (sub.subset (List.mem_cons_self ..))
    exact ⟨⟨t,w⟩::R,ok.cons fresh,by simp [eq]⟩

theorem plan_all (B : Budget I) : ∃ R : List (Switch v g), Good B R ∧ R.map Switch.task = I.tasks :=
  build_plan B I.tasks (List.Sublist.refl _)

end BHPT.Binary
