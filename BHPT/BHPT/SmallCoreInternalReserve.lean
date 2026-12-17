module
public import BHPT.SmallCoreCoreFrames

@[expose] public section

/-! The exact internal bill spends at most one copy per guest and
per tail per head. Remove precisely those copies, keep the original
sample expansion, and extract the promised regular reserve. -/
namespace BHPT.SmallCore.BlockEligibility.Internal
open SafePairs SampleFactorial SampleFactorial.Tickets
variable {b m p : Nat} {G : BipartiteCopies m b p} {C : TicketRows G}
variable {H : Graph b} {spent : List (Fin p)} {paid : List (Fin p × Fin b)}

theorem used_key_degree [DecidableEq α]
    (D : C.Serial (incoming H) (List.finRange b) spent paid)
    (key : Fin p→α) (x : α)
    (atHead : ∀ {y U} (E : C.HeadPay y U (incoming H y)) {x x'},
      key (E.take x)=key (E.take x')→x=x') :
    (bucket (paid.map Prod.fst) key x).length≤b := by
  let L := paid.filter (fun a => decide (key a.1=x))
  have pay : paid.Nodup :=
    List.Pairwise.of_map Prod.fst (fun _ _ ne e => ne (congrArg Prod.fst e))
      (D.exact_copy_unique (fun y _ => incoming_nodup H y))
  have ld : L.Nodup := pay.filter _
  have nd : (L.map Prod.snd).Nodup := by
    apply List.pairwise_map.mpr
    apply ld.imp_of_mem
    intro a c am cm ne heads
    have p := List.mem_filter.mp am
    have q := List.mem_filter.mp cm
    exact ne (D.key_unique (List.nodup_finRange _) key atHead p.1 q.1 heads
      ((of_decide_eq_true p.2).trans (of_decide_eq_true q.2).symm))
  have sub : (L.map Prod.snd)⊆List.finRange b := fun _ _ => List.mem_finRange _
  have count := nd.length_le_of_subset sub
  rw [List.length_map,List.length_finRange] at count
  change ((paid.map Prod.fst).filter (fun a => decide (key a=x))).length≤b
  rw [List.filter_map,List.length_map]
  exact count

theorem used_guest_degree (D : C.Serial (incoming H) (List.finRange b) spent paid) (x : Fin m) :
    (bucket (paid.map Prod.fst) G.left x).length≤b :=
  used_key_degree D G.left x (fun {_ _} X {_ _} e => X.guest_distinct e)

theorem used_tail_degree (D : C.Serial (incoming H) (List.finRange b) spent paid) (x : Fin b) :
    (bucket (paid.map Prod.fst) G.right x).length≤b :=
  used_key_degree D G.right x (fun {_ _} X {a c} e =>
    Subtype.ext ((X.tail a).symm.trans (e.trans (X.tail c))))

theorem degree_after_removal [DecidableEq α] (key : Fin p→α) (x : α) (spent : List (Fin p)) :
    (bucket ((List.finRange p).filter (fun e => decide (e∉spent))) key x).length≤
      (bucket (List.finRange p) key x).length ∧
    (bucket (List.finRange p) key x).length≤
      (bucket ((List.finRange p).filter (fun e => decide (e∉spent))) key x).length+(bucket spent key x).length := by
  let L := bucket (List.finRange p) key x
  let fill := L.filter (fun e => decide (e∉spent))
  let lost := L.filter (fun e => !decide (e∉spent))
  have a : bucket ((List.finRange p).filter (fun e => decide (e∉spent))) key x=fill := by
    change ((List.finRange p).filter (fun e => decide (e∉spent))).filter (fun e => decide (key e=x))=
        ((List.finRange p).filter (fun e => decide (key e=x))).filter (fun e => decide (e∉spent))
    simp only [List.filter_filter,Bool.and_comm]
  rw [a]
  have t : fill.length+lost.length=L.length := Graph.length_filter_split L _
  have sub : lost⊆bucket spent key x := by
    intro u um
    have r := List.mem_filter.mp um
    have q := List.mem_filter.mp r.1
    have up : u∈spent := by
      by_cases yes : u∈spent
      · exact yes
      · simp [yes] at r
    exact List.mem_filter.mpr ⟨up,q.2⟩
  have ld : lost.Nodup := ((List.nodup_finRange _).filter _).filter _
  have k := ld.length_le_of_subset sub
  change fill.length≤L.length ∧ L.length≤fill.length+(bucket spent key x).length
  constructor <;> omega

theorem restrict_degree [DecidableEq α] (L : List (Fin p)) (key : Fin p→α) (x : α) :
    (bucket (List.finRange L.length) (fun e => key (L.get e)) x).length=(bucket L key x).length := by
  have enum : (List.finRange L.length).map L.get=L := by
    apply List.ext_getElem
    · simp
    · intro i a c
      simp
  change ((List.finRange L.length).filter (fun e => decide (key (L.get e)=x))).length=
    (L.filter (fun e => decide (key e=x))).length
  have p := congrArg (fun (M : List (Fin p)) => (M.filter (fun e => decide (key e=x))).length) enum
  simpa only [List.filter_map,List.length_map,Function.comp_def] using p


private theorem one_degree_band (key : Fin p→α) [DecidableEq α] (x : α)
    (spent : List (Fin p)) (t e : Rat)
    (cost : (bucket spent key x).length≤b)
    (original : t-e≤((bucket (List.finRange p) key x).length:Rat) ∧
      ((bucket (List.finRange p) key x).length:Rat)≤t+e) :
    t-(e+(b:Rat))≤((bucket ((List.finRange p).filter (fun f => decide (f∉spent))) key x).length:Rat) ∧
      ((bucket ((List.finRange p).filter (fun f => decide (f∉spent))) key x).length:Rat)≤t+(e+(b:Rat)) := by
  let old := (bucket (List.finRange _) key x).length
  let rem := (bucket ((List.finRange p).filter (fun f => decide (f∉spent))) key x).length
  let del := (bucket spent key x).length
  have step := degree_after_removal key x spent
  change rem≤old ∧ old≤rem+del at step
  have a : (rem:Rat)≤(old:Rat) := Rat.natCast_le_natCast.mpr step.1
  have c : (old:Rat)≤(rem:Rat)+(del:Rat) := by
    rw [←Rat.natCast_add]
    exact Rat.natCast_le_natCast.mpr step.2
  have k : (del:Rat)≤(b:Rat) := Rat.natCast_le_natCast.mpr cost
  have b0 := Rat.natCast_nonneg (a:=b)
  change t-e≤(old:Rat) ∧ (old:Rat)≤t+e at original
  change t-(e+(b:Rat))≤(rem:Rat) ∧ (rem:Rat)≤t+(e+(b:Rat))
  constructor <;> grind

namespace Original
variable {F : Family b} {Host : Graph b} (P : MultiLeaf.Frames F Host)
variable (H : Graph b) {C : TicketRows (MultiLeaf.copies P)}
  {paid : List (Copy P × Fin b)} {spent : List (Copy P)}

theorem residual_degree_band (D : C.Serial (incoming H) (List.finRange b) spent paid)
    (t e : Rat) (band : (MultiLeaf.copies P).DegreeBand t e) :
    (residualGraph P (paid.map Prod.fst)).DegreeBand t (e+(b:Rat)) := by
  rcases band with ⟨left,right⟩
  constructor
  · intro x
    unfold BipartiteCopies.leftDegree residualGraph BipartiteCopies.restrict
    rw [restrict_degree]
    exact one_degree_band _ x (paid.map Prod.fst) t e (used_guest_degree D x) (left x)
  · intro x
    unfold BipartiteCopies.rightDegree residualGraph BipartiteCopies.restrict
    rw [restrict_degree]
    exact one_degree_band _ x (paid.map Prod.fst) t e (used_tail_degree D x) (right x)

theorem internal_keeps_sample {q : Nat} {B : Rat} (L : List (TaggedParent P q B))
    (D : C.Serial (incoming H) (List.finRange b) spent paid)
    (tag : ∀ e,C.sample e=true↔parentOf P e∈L.map TaggedParent.original) :
    ∀ e∈paid.map Prod.fst,parentOf P e∉L.map TaggedParent.original := by
  intro e ep member
  obtain ⟨v,vp,rfl⟩ := List.mem_map.mp ep
  have preserved := (D.all_fresh v vp).2.1
  rw [(tag _).mpr member] at preserved
  contradiction

theorem native_internal_reserve {q : Nat} {B : Rat} (B0 : 0<B) (L : List (TaggedParent P q B))
    (tr : List (Fin b)) (length : tr.length=L.length) (wherePlaced : realizedParent P L tr)
    (distinct : (L.map TaggedParent.original).Nodup)
    (D : C.Serial (incoming H) (List.finRange b) spent paid)
    (tag : ∀ e,C.sample e=true↔parentOf P e∈L.map TaggedParent.original)
    (A : Rat) (expand : ∀ X Y : List (Fin b),X.Nodup→Y.Nodup→X.length=Y.length→X.length≤b/2→
      (1:Rat)/5*A*(X.length:Rat)≤(originalHits (L.map (toSite P B0)) tr X (complementary Y)).sum)
    (b2 : 2≤b) (t : Nat) (δ e : Rat) (δ0 : 0≤δ)
    (before : (MultiLeaf.copies P).DegreeBand (t:Rat) e) (budget : e+(b:Rat)≤δ*(t:Rat))
    (credit : 125*δ*(t:Rat)≤A*B) :
    (TicketRows.native_edges H D).Perm H.edges ∧
      Nonempty ((residualGraph P (paid.map Prod.fst)).Reserve (standardDegree t)) := by
  have base := residual_degree_band P H D (t:Rat) e before
  have band : (residualGraph P (paid.map Prod.fst)).DegreeBand (t:Rat) (δ*(t:Rat)) := by
    rcases base with ⟨left,right⟩
    constructor
    · intro i; have h := left i; constructor <;> grind
    · intro i; have h := right i; constructor <;> grind
  exact ⟨TicketRows.native_edges_exact H D,standard_reserve P B0 L tr length wherePlaced distinct (paid.map Prod.fst)
    (internal_keeps_sample P H L D tag) A expand b2 t δ δ0 band credit⟩

end Original
end BHPT.SmallCore.BlockEligibility.Internal
