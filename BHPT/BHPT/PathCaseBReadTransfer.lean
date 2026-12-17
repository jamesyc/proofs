module
public import BHPT.PathCaseBMaskLedger
public import BHPT.PathCaseFMenu
public import BHPT.PathCaseRawThinHook

@[expose] public section

/-! Actual finite Stage-B test readout from the common P2/P3 draw.
Deleting named physical edge and leaf slots preserves the measured
joint products, with a charge per address (no new independence). -/
namespace BHPT.PathCase
open BHPT.SmallCore BHPT.Coins BHPT.Nibble
variable {v g : Nat}

namespace RawStar
variable (S : RawStar v g)

noncomputable def tests (G : Graph v) (f : Fin g→Fin v→Bool) :
    List (Fin v→Bool) :=
  S.centers.map (AdjBit G) ++ S.flags.map (fun t x => f t.1 x == t.2)

noncomputable def physicalCount (G : Graph v) (f : Fin g→Fin v→Bool) : Nat :=
  (List.finRange v).countP (condition (S.tests G f))

theorem condition_true (G : Graph v) (f : Fin g→Fin v→Bool) (x : Fin v) :
    condition (S.tests G f) x=true ↔
      (∀ y∈S.centers,G.Adj y x) ∧ (∀ a∈S.flags,f a.1 x=a.2) := by
  rw [show condition (S.tests G f) x=
    ((S.centers.all fun y => AdjBit G y x) && (S.flags.all fun a => f a.1 x == a.2)) from
    by simp [condition,tests,List.all_append,List.all_map,Function.comp_def]]
  simp [List.all_eq_true,adjBit_true]

theorem actual_count (ω : RawAddress v g→Bool) :
    (S.hits ω).length=S.physicalCount (rawGraph ω) (rawAllowed ω) := by
  rw [physicalCount,List.countP_eq_length_filter]
  have nd : (S.hits ω).Nodup := by
    have n : (S.targets.attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact Hall.without_nodup (List.nodup_finRange v)
    unfold hits
    exact (List.filter_sublist.map Subtype.val).nodup n
  have nd' : ((List.finRange v).filter (condition (S.tests (rawGraph ω) (rawAllowed ω)))).Nodup :=
    (List.nodup_finRange v).filter _
  have eq (x : Fin v) : x∈S.hits ω ↔
      x∈(List.finRange v).filter (condition (S.tests (rawGraph ω) (rawAllowed ω))) := by
    rw [S.mem_hits,List.mem_filter,S.condition_true]
    simp
  exact Nat.le_antisymm (nd.length_le_of_subset (fun x => (eq x).mp))
    (nd'.length_le_of_subset (fun x => (eq x).mpr))

theorem payment_change (A B : Graph v) (f f' : Fin g→Fin v→Bool) (k e : Nat)
    (edges : ∀ x,edits (List.finRange v) (AdjBit A x) (AdjBit B x)≤k)
    (slots : ∀ i,edits (List.finRange v) (f i) (f' i)≤e) :
    let a := S.physicalCount A f
    let b := S.physicalCount B f'
    let debit := S.centers.length*k+S.flags.length*e
    a≤b+debit ∧ b≤a+debit := by
  let W := List.finRange v
  let U := S.centers.map (fun x => (AdjBit A x,AdjBit B x)) ++
    S.flags.map (fun t => ((fun x => f t.1 x == t.2),(fun x => f' t.1 x == t.2)))
  have a : U.map Prod.fst=S.tests A f := by simp [U,tests,List.map_map,Function.comp_def]
  have b : U.map Prod.snd=S.tests B f' := by simp [U,tests,List.map_map,Function.comp_def]
  have x := pattern_change W U
  dsimp only at x ⊢
  rw [a,b] at x
  have E1 : ∀ L : List (Fin v), (L.map (fun x => edits W (AdjBit A x) (AdjBit B x))).sum≤L.length*k := by
    intro L
    induction L with
    | nil => simp
    | cons h L ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have hq : edits W (AdjBit A h) (AdjBit B h)≤k := edges h
      omega
  have E2 : ∀ L : List (Fin g×Bool), (L.map (fun t =>
      edits W (fun x => f t.1 x == t.2) (fun x => f' t.1 x == t.2))).sum≤L.length*e := by
    intro L
    induction L with
    | nil => simp
    | cons h L ih =>
      have he : edits W (fun x => f h.1 x == h.2) (fun x => f' h.1 x == h.2)≤e := by
        rcases h with ⟨i,bit⟩
        cases bit
        · have e' := edits_not W (f i) (f' i)
          simpa using Nat.le_trans (Nat.le_of_eq e') (slots i)
        · simpa using slots i
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have loss : (U.map fun t => edits W t.1 t.2).sum≤S.centers.length*k+S.flags.length*e := by
    simp only [U,List.map_append,List.map_map,Function.comp_def,List.sum_append]
    exact Nat.add_le_add (E1 _) (E2 _)
  exact ⟨Nat.le_trans x.1 (Nat.add_le_add_left loss _),Nat.le_trans x.2 (Nat.add_le_add_left loss _)⟩

theorem single_or_pair_menu (G : Graph v) (f : Fin g→Fin v→Bool) (F : Fin v→Bool)
    (same : ∀ x,F x=true ↔ ∀ a∈S.flags,f a.1 x=a.2) :
    S.physicalCount G f=(PathMenu.eligible (k:=0) G (fun _ => F) 0 S.centers).length := by
  rw [physicalCount,List.countP_eq_length_filter]
  unfold PathMenu.eligible
  have eq : condition (S.tests G f) =
      (fun x => F x && S.centers.all (fun y => AdjBit G x y)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [S.condition_true,Bool.and_eq_true,List.all_eq_true,same]
    simp only [adjBit_true]
    exact ⟨fun h => ⟨h.2,fun y hy => G.adj_symm (h.1 y hy)⟩,
      fun h => ⟨fun y hy => G.adj_symm (h.2 y hy),h.1⟩⟩
  rw [eq]

/-- Ready-to-use real B.v bounds. The constants are the observed raw
normalized error, original raw-to-A edge/slot edits, and exact parity
charges; not a second B density hypothesis. -/
theorem from_receipt {L : LeafRoster v g} {H : Graph v} {P : List (Fin v × Fin v)}
    {PC q : Nat} (R : LeafRoster.BReceipt (L:=L) (H:=H) P PC q)
    (ω : RawAddress v g→Bool) (s : Fin g→Rat) (p ε : Rat) (v0 : 0<v)
    (r u GC : Nat)
    (ea : ∀ x,edits (List.finRange v) (AdjBit (rawGraph ω) x) (AdjBit H x)≤r)
    (sa : ∀ i,edits (List.finRange v) (rawAllowed ω i) (L.allowed i)≤u)
    (gc : ∀ i,L.guestCount i≤GC)
    (sample : Box (((S.hits ω).length:Rat)*(v:Rat)⁻¹-S.forecast p s) ε) :
    let debit := S.centers.length*(r+(PC+q+1))+S.flags.length*(u+GC)
    (S.forecast p s-ε)*(v:Rat)-(debit:Rat)≤(S.physicalCount R.residual R.free:Rat) ∧
    (S.physicalCount R.residual R.free:Rat)≤(S.forecast p s+ε)*(v:Rat)+(debit:Rat) := by
  let debit := S.centers.length*(r+(PC+q+1))+S.flags.length*(u+GC)
  have e := S.payment_change (rawGraph ω) R.residual (rawAllowed ω) R.free (r+(PC+q+1)) (u+GC)
    (fun x => Nat.le_trans (edits_chain _ _ _ _) (Nat.add_le_add (ea x) (R.graph_debit x)))
    (fun i => Nat.le_trans (edits_chain _ _ _ _) (Nat.add_le_add (sa i) (Nat.le_trans (R.free_row_debit i) (gc i))))
  dsimp only at e
  rw [←S.actual_count] at e
  have el := Rat.natCast_le_natCast.mpr e.1
  have eu := Rat.natCast_le_natCast.mpr e.2
  simp only [Rat.natCast_add] at el eu
  have vn : 0<(v:Rat) := Rat.natCast_pos.mpr v0
  have nz := Rat.ne_of_gt vn
  have e0 : ((((S.hits ω).length:Rat)*(v:Rat)⁻¹-S.forecast p s))*(v:Rat)=
      ((S.hits ω).length:Rat)-S.forecast p s*(v:Rat) := by
    rw [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.mul_assoc,Rat.inv_mul_cancel _ nz,
      Rat.mul_one,Rat.sub_eq_add_neg]
  have U := Rat.mul_le_mul_of_nonneg_right sample.2 (Rat.le_of_lt vn)
  have V := Rat.mul_le_mul_of_nonneg_right sample.1 (Rat.le_of_lt vn)
  rw [e0] at U V
  rw [Rat.neg_mul] at V
  change (S.forecast p s-ε)*(v:Rat)-(debit:Rat)≤_ ∧ _≤(S.forecast p s+ε)*(v:Rat)+(debit:Rat)
  simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul]
  dsimp [debit]
  simp only [Rat.natCast_add]
  constructor <;> grind

end RawStar
end BHPT.PathCase
