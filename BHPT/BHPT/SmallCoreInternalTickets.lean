module
public import BHPT.SmallCoreInternalMask

@[expose] public section

/-! Internal payments name original pending-leaf tickets, not only
guest/parent keys. An independently selected head never reuses a
ticket or a guest label within its own batch. -/
namespace BHPT.SmallCore.BlockEligibility.Internal
open SafePairs
variable {m b p : Nat}

structure TicketRows (G : BipartiteCopies m b p) where
  ordinary : Fin p→Bool
  permitted : Fin m→Fin b→Bool
  owner : Fin b→Fin m→Bool
  sample : Fin p→Bool

namespace TicketRows
variable {G : BipartiteCopies m b p} (P : TicketRows G)

def candidates (x : Fin b) (i : Fin m) (spent : List (Fin p)) (normal : Bool) : List (Fin p) :=
  (List.finRange p).filter (fun e =>
    decide (G.right e=x ∧ G.left e=i ∧ e∉spent) && (P.ordinary e==normal) && !(P.sample e))

theorem candidates_iff (x : Fin b) (i : Fin m) (spent : List (Fin p)) (normal : Bool) (e : Fin p) :
    e∈P.candidates x i spent normal↔
      G.right e=x ∧ G.left e=i ∧ e∉spent ∧ P.ordinary e=normal ∧ P.sample e=false := by
  simp only [candidates,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,Bool.not_eq_true']
  grind

def support (y : Fin b) (spent : List (Fin p)) (normal : Bool) (x : Fin b) (i : Fin m) : Prop :=
  P.permitted i y=true ∧ (normal=false→P.owner x i=true) ∧ 0<(P.candidates x i spent normal).length

instance (y : Fin b) (spent : List (Fin p)) (normal : Bool) (x : Fin b) (i : Fin m) :
    Decidable (P.support y spent normal x i) := by unfold support; infer_instance

def available (y : Fin b) (spent : List (Fin p)) (normal : Bool) (x : Fin b) (i : Fin m) : Rat :=
  if P.support y spent normal x i then ((P.candidates x i spent normal).length:Rat) else 0

theorem avail_nonneg (y : Fin b) (spent : List (Fin p)) (normal : Bool) (x : Fin b) (i : Fin m) :
    0≤P.available y spent normal x i := by unfold available; split <;> first | exact Rat.natCast_nonneg | decide

theorem avail_blocked (y : Fin b) (spent : List (Fin p)) (normal : Bool) (x : Fin b) (i : Fin m)
    (no : ¬P.support y spent normal x i) : P.available y spent normal x i=0 := by simp [available,no]

structure RowPay (P : TicketRows G) (y : Fin b) (spent : List (Fin p)) (normal : Bool)
    (tails : List (Fin b)) (guests : List (Fin m)) where
  take : {x // x∈tails}→Fin p
  guest : ∀ x,G.left (take x)∈guests
  tail : ∀ x,G.right (take x)=x.val
  fresh : ∀ x,take x∉spent
  normal_kind : ∀ x,P.ordinary (take x)=normal
  sample_kept : ∀ x,P.sample (take x)=false
  safe : ∀ x,P.permitted (G.left (take x)) y=true
  own : ∀ x,normal=false→P.owner x.val (G.left (take x))=true
  guest_distinct : ∀ {x x'},G.left (take x)=G.left (take x')→x=x'

namespace RowPay
variable {P} {y : Fin b} {spent : List (Fin p)} {normal : Bool} {tails : List (Fin b)} {guests : List (Fin m)}

def paid (B : P.RowPay y spent normal tails guests) : List (Fin p) := tails.attach.map B.take

theorem paid_count (B : P.RowPay y spent normal tails guests) : B.paid.length=tails.length := by simp [paid]

theorem paid_fresh (B : P.RowPay y spent normal tails guests) (e : Fin p) (h : e∈B.paid) : e∉spent := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact B.fresh x

theorem paid_sample_kept (B : P.RowPay y spent normal tails guests) (e : Fin p) (h : e∈B.paid) :
    P.sample e=false := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact B.sample_kept x

theorem take_injective (B : P.RowPay y spent normal tails guests) {x x' : {x // x∈tails}}
    (eq : B.take x=B.take x') : x=x' :=
  B.guest_distinct (congrArg G.left eq)

theorem paid_nodup (B : P.RowPay y spent normal tails guests) (nd : tails.Nodup) : B.paid.Nodup := by
  have ok : (tails.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have okay := List.Pairwise.of_map Subtype.val (fun _ _ ne e => ne (congrArg Subtype.val e)) ok
  exact List.pairwise_map.mpr (okay.imp (fun ne eq => ne (B.take_injective eq)))

theorem paid_tail_count (B : P.RowPay y spent normal tails guests) (nd : tails.Nodup) (x : Fin b) :
    (bucket B.paid G.right x).length=if x∈tails then 1 else 0 := by
  have e : B.paid.map G.right=tails := by
    unfold paid
    rw [List.map_map]
    have h : tails.attach.map (G.right ∘ B.take)=tails.attach.map Subtype.val :=
      List.map_congr_left (fun a _ => B.tail a)
    rw [h,List.attach_map_subtype_val]
  have count : (bucket B.paid G.right x).length=(tails.filter (fun v => decide (v=x))).length := by
    change (B.paid.filter (fun a => decide (G.right a=x))).length=_
    have h := congrArg (fun L => (L.filter (fun v => decide (v=x))).length) e
    simpa only [List.filter_map,List.length_map,Function.comp_def] using h
  rw [count]
  have p : (tails.filter (fun v => decide (v=x))).Perm (if x∈tails then [x] else []) := by
    by_cases yes : x∈tails
    · rw [ite_eq_left yes]
      apply (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
      intro z
      constructor
      · intro h
        have eq : z=x := of_decide_eq_true (List.mem_filter.mp h).2
        simp [eq]
      · intro h
        have eq := List.mem_singleton.mp h
        exact List.mem_filter.mpr ⟨eq.symm ▸ yes,decide_eq_true eq⟩
    · rw [ite_eq_right yes]
      apply (List.perm_ext_iff_of_nodup (nd.filter _) List.nodup_nil).mpr
      intro z
      constructor
      · intro h
        have a := List.mem_filter.mp h
        exact False.elim (yes ((of_decide_eq_true a.2) ▸ a.1))
      · simp
  have h := p.length_eq
  by_cases yes : x∈tails <;> simpa [yes] using h

end RowPay

noncomputable def pay_from_matching (y : Fin b) (spent : List (Fin p)) (normal : Bool)
    (tails : List (Fin b)) (guests : List (Fin m))
    (B : Hall.Selection (P.support y spent normal) tails guests) : P.RowPay y spent normal tails guests := by
  let k (x : {x // x∈tails}) := (P.candidates x.val (B.pick x) spent normal).get
    ⟨0,(B.legal x).2.2.2⟩
  have original (x : {x // x∈tails}) := (P.candidates_iff x.val (B.pick x) spent normal (k x)).mp
    (List.get_mem _ _)
  refine ⟨k,?_,fun x => (original x).1,fun x => (original x).2.2.1,
    fun x => (original x).2.2.2.1,fun x => (original x).2.2.2.2,?_,?_,?_⟩
  · intro x
    rw [(original x).2.1]
    exact (B.legal x).1
  · intro x
    rw [(original x).2.1]
    exact (B.legal x).2.1
  · intro x h
    rw [(original x).2.1]
    exact (B.legal x).2.2.1 h
  · intro x y eq
    rw [(original x).2.1,(original y).2.1] at eq
    exact B.injective eq

theorem ordinary_payment (y : Fin b) (spent : List (Fin p))
    (tails : List (Fin b)) (guests : List (Fin m))
    (nd : tails.Nodup) (gn : guests.Nodup) (t : Rat) (t0 : 0<t)
    (row : ∀ x∈tails,(75:Rat)/100*t≤rowMass guests (P.available y spent true x))
    (col : ∀ i∈guests,rowMass tails (fun x => P.available y spent true x i)≤(59:Rat)/100*t) :
    Nonempty (P.RowPay y spent true tails guests) := by
  obtain ⟨B⟩ := ordinary_matching tails guests (P.support y spent true) (P.available y spent true) t t0 nd gn
    (fun x _ i _ => P.avail_nonneg _ _ _ x i) (fun x _ i _ h => P.avail_blocked _ _ _ x i h) row col
  exact ⟨P.pay_from_matching y spent true tails guests B⟩

theorem exceptional_payment (y : Fin b) (spent : List (Fin p))
    (tails : List (Fin b)) (guests : List (Fin m))
    (nd : tails.Nodup) (gn : guests.Nodup)
    (expands : ∀ X : List (Fin b),X.Nodup→X⊆tails→
      3*X.length≤(Hall.neighbors (fun x i => P.owner x i=true) X guests).length)
    (two : ∀ x∈tails,(guests.filter (fun i => decide (P.owner x i=true ∧
      ¬P.support y spent false x i))).length≤2) :
    Nonempty (P.RowPay y spent false tails guests) := by
  obtain ⟨B⟩ := exceptional_matching tails guests (fun x i => P.owner x i=true) (P.support y spent false)
    nd gn expands two
  exact ⟨P.pay_from_matching y spent false tails guests B⟩

end TicketRows
end BHPT.SmallCore.BlockEligibility.Internal
