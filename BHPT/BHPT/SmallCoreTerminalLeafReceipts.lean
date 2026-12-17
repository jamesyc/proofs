module
public import BHPT.SmallCoreLeafLedgerExact
public import BHPT.SmallCoreSampleTickets

@[expose] public section

/-! An exact receipt ledger on original leaf tickets, as produced by
the internal, cycle, first and second phases. Construct the native
graft rather than assuming already-embedded full trees. -/
namespace BHPT.SmallCore.MultiLeaf
open Binary
variable {F : Family m} {H : Graph v} (P : Frames F H)

abbrev Receipt := Fin (tape P).length × Fin v

def receiptName (e : Receipt P) : Orientation.Arc v :=
  Orientation.name (tailOf P e.1,e.2)

structure ExactReceipts (J : Graph v) where
  rows : List (Receipt P)
  indexPerm : (rows.map Prod.fst).Perm (List.finRange (tape P).length)
  physical : ∀ e∈rows,J.Adj (tailOf P e.1) e.2
  noDoubleHead : ∀ a∈rows,∀ b∈rows,(copies P).left a.1=(copies P).left b.1→a.2=b.2→a=b
  nameND : (rows.map (receiptName P)).Nodup
  away : ∀ e∈rows,∀ y∈(P ((copies P).left e.1)).live,
    e.2≠(P ((copies P).left e.1)).placed.image y

namespace ExactReceipts
variable {P} {J : Graph v} (S : ExactReceipts P J)

theorem indexND : (S.rows.map Prod.fst).Nodup :=
  S.indexPerm.nodup_iff.mpr (List.nodup_finRange _)

theorem entry_found (e : Fin (tape P).length) : ∃ a : Fin v,(e,a)∈S.rows := by
  obtain ⟨r,m,eq⟩ := List.mem_map.mp (S.indexPerm.mem_iff.mpr (List.mem_finRange e))
  exact ⟨r.2,by cases r; cases eq; exact m⟩

noncomputable def chosen (e : Fin (tape P).length) : Fin v := Classical.choose (S.entry_found e)

theorem chosen_mem (e : Fin (tape P).length) : (e,S.chosen e)∈S.rows :=
  Classical.choose_spec (S.entry_found e)

theorem chosen_exact (e : Receipt P) (em : e∈S.rows) : S.chosen e.1=e.2 :=
  congrArg Prod.snd (eq_of_nodup_key _ Prod.fst S.indexND (S.chosen_mem e.1) em rfl)

noncomputable def toLeafBill : BipartiteCopies.LeafBill (copies P) J (fun _ => List.finRange v) where
  head := S.chosen
  legal _ := List.mem_finRange _
  adjacent e := S.physical _ (S.chosen_mem e)
  new_guest_label e f eq same :=
    congrArg Prod.fst (S.noDoubleHead _ (S.chosen_mem e) _ (S.chosen_mem f) eq same)
  new_tail_edge e f eq same := by
    apply congrArg Prod.fst (eq_of_nodup_key _ (receiptName P) S.nameND (S.chosen_mem e) (S.chosen_mem f) ?_)
    unfold receiptName
    rw [show tailOf P e=tailOf P f from eq,same]
  no_reverse e f eq₀ eq₁ := by
    have mid : receiptName P (e,S.chosen e)=receiptName P (f,S.chosen f) := by
      unfold receiptName
      change Orientation.name (tailOf P e,S.chosen e)=Orientation.name (tailOf P f,S.chosen f)
      rw [show tailOf P e=S.chosen f from eq₀,show tailOf P f=S.chosen e from eq₁]
      exact Orientation.name_swap (S.chosen e,S.chosen f)
    have same := eq_of_nodup_key _ (receiptName P) S.nameND (S.chosen_mem e) (S.chosen_mem f) mid
    have ids : e=f := congrArg Prod.fst same
    subst f
    exact J.adj_ne (S.physical _ (S.chosen_mem e)) eq₀

theorem unused (i : Fin m) (x : {x : Fin (F i).order // x∈(P i).pending})
    (y : Fin (F i).order) (ym : y∈(P i).live) :
    headFor P S.toLeafBill i x≠(P i).placed.image y := by
  have h := S.away (identify P x.property,S.chosen (identify P x.property))
    (S.chosen_mem _) 
  rw [copies_guest P x.property] at h
  exact h y ym

theorem actual (e : Fin (tape P).length) :
    (S.toLeafBill.physical e).val=receiptName P (e,S.chosen e) := by
  rw [BipartiteCopies.LeafBill.physical,Leaf.name_ofDistinct]
  rfl

theorem rows_by_ID :
    ((List.finRange (tape P).length).map (fun i => (i,S.chosen i))).Perm S.rows := by
  have L : ((List.finRange (tape P).length).map (fun i => (i,S.chosen i))).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq => ne (congrArg Prod.fst eq)))
  have R : S.rows.Nodup := List.Pairwise.of_map Prod.fst
    (fun _ _ ne eq => ne (congrArg Prod.fst eq)) S.indexND
  apply (List.perm_ext_iff_of_nodup L R).mpr
  intro a
  constructor
  · intro am
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp am
    exact S.chosen_mem i
  · intro am
    exact List.mem_map.mpr ⟨a.1,List.mem_finRange _,Prod.ext rfl (S.chosen_exact _ am)⟩

theorem names_eq : (S.toLeafBill.spent.map Subtype.val).Perm (S.rows.map (receiptName P)) := by
  have p := (S.rows_by_ID).map (receiptName P)
  rw [List.map_map] at p
  unfold BipartiteCopies.LeafBill.spent
  rw [List.map_map]
  change ((List.finRange _).map (fun e => (S.toLeafBill.physical e).val)).Perm _
  change ((List.finRange _).map (fun e => receiptName P (e,S.chosen e))).Perm _ at p
  simpa only [S.actual] using p

/-- Preserve every already-placed image and graft every original
pending leaf. The exact named edge ledger is the old native core
ledger followed by the physical rows, up to permutation. -/
theorem exact_embeddings (inside : J.edges⊆H.edges) :
    ∃ E : (i : Fin m)→Edge.Embedding (F i).order v,
      (∀ i x,x∈(P i).live→(E i).toFun x=(P i).placed.image x) ∧
      ((Leaf.occurrences F).map (fun a => (Edge.map (E a.1) a.2).val)).Perm
        (oldNames P++S.rows.map (receiptName P)) := by
  let E := originalEmbeddings P S.toLeafBill inside S.unused
  exact ⟨E,fun i x hx => map_live P S.toLeafBill inside S.unused (i:=i) (x:=x) hx,
    (exact_graft_names P S.toLeafBill inside S.unused).trans
      ((List.Perm.refl (oldNames P)).append S.names_eq)⟩

end ExactReceipts
end BHPT.SmallCore.MultiLeaf
