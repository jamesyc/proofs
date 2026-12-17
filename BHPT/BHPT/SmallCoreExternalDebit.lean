module
public import BHPT.SmallCoreExternalBill

@[expose] public section
namespace BHPT.SmallCore.Regular
open SafePairs BlockEligibility SampleFactorial.Tickets
namespace Panel
variable {F : Family b} {δ : Rat} {B : SettledBlock F δ} (A : Panel B v)

noncomputable def charged := (List.finRange A.requests.length).map A.idAt
noncomputable def ledger := B.paid.map Prod.fst++A.charged
noncomputable def remainder := residualIDs B.core.frames A.ledger

theorem partition : (A.charged++A.remainder).Perm (residualIDs B.core.frames (B.paid.map Prod.fst)) := by
  have p := List.nodup_append.mp A.payment_ids
  have nd : (A.charged++A.remainder).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨p.2.1,residual_ids_nodup _ _,?_⟩
    intro x hx y hy eq
    subst y
    exact (residual_id_iff _).mp hy (List.mem_append_right _ hx)
  apply (List.perm_ext_iff_of_nodup nd (residual_ids_nodup _ _)).mpr
  intro x
  rw [List.mem_append,remainder,residual_id_iff,residual_id_iff,ledger,List.mem_append]
  by_cases h : x∈A.charged
  · exact ⟨fun _ g => p.2.2 x g x h rfl,fun _ => .inl h⟩
  · simp [h]

theorem accounting : A.requests.length+A.remainder.length=
    (residualIDs B.core.frames (B.paid.map Prod.fst)).length := by
  simpa only [charged,List.length_append,List.length_map,List.length_finRange]
    using A.partition.length_eq

theorem cost (key : Table.ID B→Fin b) (x : Fin b)
    (inject : ∀ e f,key (A.idAt e)=key (A.idAt f)→A.target e=A.target f→e=f) :
    (bucket A.charged key x).length≤A.heads.length := by
  let L := (List.finRange A.requests.length).filter (fun e => decide (key (A.idAt e)=x))
  have nd : L.Nodup := (List.nodup_finRange _).filter _
  have proper : (L.map A.target).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro e f em fm ne same
    exact ne (inject e f ((of_decide_eq_true (List.mem_filter.mp em).2).trans
      (of_decide_eq_true (List.mem_filter.mp fm).2).symm) same)
  have sub : L.map A.target⊆A.heads := by
    intro z hz
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
    exact List.get_mem _ _
  have h := proper.length_le_of_subset sub
  rw [List.length_map] at h
  unfold bucket charged
  rw [List.filter_map,List.length_map]
  exact h

theorem charge_guest (i : Fin b) :
    (bucket A.charged (MultiLeaf.copies B.core.frames).left i).length≤A.heads.length :=
  A.cost _ _ (fun _ _ eq h => A.guest_unique eq h)

theorem charge_tail (x : Fin b) :
    (bucket A.charged (MultiLeaf.copies B.core.frames).right x).length≤A.heads.length := by
  apply A.cost
  intro e f eq h
  rw [A.tail_at,A.tail_at] at eq
  exact A.index_unique (Prod.ext (A.same_head h) eq)

private theorem debit (key : Table.ID B→Fin b) (x : Fin b) (t w : Rat)
    (cost : (bucket A.charged key x).length≤A.heads.length)
    (raw : t-w≤((bucket (residualIDs B.core.frames (B.paid.map Prod.fst)) key x).length:Rat) ∧
      ((bucket (residualIDs B.core.frames (B.paid.map Prod.fst)) key x).length:Rat)≤t+w) :
    t-(w+(A.heads.length:Rat))≤((bucket A.remainder key x).length:Rat) ∧
      ((bucket A.remainder key x).length:Rat)≤t+w := by
  have cnt := (A.partition.filter (fun e => decide (key e=x))).length_eq
  rw [List.filter_append,List.length_append] at cnt
  have eq := congrArg (fun a : Nat => (a:Rat)) cnt
  rw [Rat.natCast_add] at eq
  have hi := Rat.natCast_le_natCast.mpr cost
  have lo : 0≤((bucket A.charged key x).length:Rat) := Rat.natCast_nonneg
  unfold bucket at hi lo raw ⊢
  constructor <;> grind

theorem remaining_degree : (residualGraph B.core.frames A.ledger).DegreeBand
    (exactMean F) (δ*exactMean F+(A.heads.length:Rat)) := by
  have old := B.degree
  have z : 0≤(A.heads.length:Rat) := Rat.natCast_nonneg
  constructor
  · intro i
    have h := old.1 i
    unfold residualGraph at h ⊢
    rw [BipartiteCopies.restrict_left] at h ⊢
    have u := A.debit _ i _ _ (A.charge_guest i) h
    exact ⟨u.1,Rat.le_trans u.2 (by grind)⟩
  · intro x
    have h := old.2 x
    unfold residualGraph at h ⊢
    rw [BipartiteCopies.restrict_right] at h ⊢
    have u := A.debit _ x _ _ (A.charge_tail x) h
    exact ⟨u.1,Rat.le_trans u.2 (by grind)⟩
end Panel
end BHPT.SmallCore.Regular
