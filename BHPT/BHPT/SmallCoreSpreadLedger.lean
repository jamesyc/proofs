module
public import BHPT.SmallCoreSpreadLossLog
public import BHPT.SmallCoreExceptionalSpreadNativeContinuation
public import BHPT.SmallCoreExceptionalSpreadGreedy

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.SpreadMarch
open Assisted DiffuseOwner ExceptionalSpread SiteInventory RegularGreedy
open Assisted.CoreRun

variable {v w : Nat} {G : Graph v} {A B : Graph w} {old full : List (Fin v)}
  (f : PartialEmbedding G A old) (g : PartialEmbedding G B full)
open PartialEmbedding

theorem splice_payment (keep : ∀ u∈old,g.image u=f.image u) (sub : old⊆full)
    (nd : (f.payment (fun _ => true)++g.payment (resumeOwner old)).Nodup) :
    (f.payment (fun _ => true)++g.payment (resumeOwner old)).Perm (g.payment (fun _ => true)) := by
  apply (List.perm_ext_iff_of_nodup nd (g.payment_nodup _)).mpr
  intro a
  have copy (e : Edge v) (hm : e∈ownedSource G old (fun _ => true))
      (nm : e∈ownedSource G full (fun _ => true)) :
      f.transport (owner:=fun _ => true) ⟨e,hm⟩=g.transport (owner:=fun _ => true) ⟨e,nm⟩ := by
    have h := mem_ownedSource.mp hm
    unfold PartialEmbedding.transport
    simp only [keep e.low h.2.1,keep e.high h.2.2.1]
  rw [List.mem_append]
  constructor
  · rintro (h|h)
    · obtain ⟨⟨e,hm⟩,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨eg,el,eh,_⟩ := mem_ownedSource.mp hm
      have nm : e∈ownedSource G full (fun _ => true) := mem_ownedSource.mpr ⟨eg,sub el,sub eh,rfl⟩
      exact List.mem_map.mpr ⟨⟨e,nm⟩,List.mem_attach ..,(copy e hm nm).symm⟩
    obtain ⟨⟨e,hm⟩,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨eg,el,eh,_⟩ := mem_ownedSource.mp hm
    exact List.mem_map.mpr ⟨⟨e,mem_ownedSource.mpr ⟨eg,el,eh,rfl⟩⟩,List.mem_attach ..,rfl⟩
  intro h
  obtain ⟨⟨e,hm⟩,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨eg,el,eh,_⟩ := mem_ownedSource.mp hm
  by_cases z : e.low∈old ∧ e.high∈old
  · have nm : e∈ownedSource G old (fun _ => true) := mem_ownedSource.mpr ⟨eg,z.1,z.2,rfl⟩
    exact Or.inl (List.mem_map.mpr ⟨⟨e,nm⟩,List.mem_attach ..,copy e nm hm⟩)
  exact Or.inr (List.mem_map.mpr ⟨⟨e,mem_ownedSource.mpr ⟨eg,el,eh,by simp [resumeOwner,z]⟩⟩,
    List.mem_attach ..,rfl⟩)

def slice (fresh : List (Fin v)) (sub : fresh⊆full) : PartialEmbedding G B fresh :=
  ⟨g.image,fun h j => g.injectiveOn (sub h) (sub j),fun h j => g.adjacent (sub h) (sub j)⟩

theorem pivot {α : Type} {E before after a b c : List α}
    (h : before.Perm (E++a++b)) (p : after.Perm (before++c)) :
    after.Perm (E++(a++c)++b) := by
  apply (p.trans (h.append_right c)).trans
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

theorem rejoin {E before after tail : List (Edge w)}
    (h : before.Perm (E++f.payment (fun _ => true)++tail))
    (p : after.Perm (before++g.payment (resumeOwner old)))
    (nd : after.Nodup) (keep : ∀ u∈old,g.image u=f.image u) (sub : old⊆full) :
    after.Perm (E++g.payment (fun _ => true)++tail) := by
  have q := pivot h p
  have no := (List.nodup_append.mp (List.nodup_append.mp (q.nodup_iff.mp nd)).1).2.1
  exact q.trans (((splice_payment f g keep sub no).append_left _).append_right _)

variable {T : Tree} {first extra : List (Fin T.order)} {W : List (Fin w)}
    (F : PartialEmbedding T.graph A first) (H : PartialEmbedding T.graph B (extra++first))

def delta := slice H extra (List.subset_append_left _ _)

theorem prepay_splice (keep : ∀ u∈first,H.image u=F.image u) (cost : Fin T.order→Nat) :
    prepay H W cost=prepay (delta H) W cost++prepay F W cost :=
  split_bill F H keep W cost

theorem regroup {α : Type} {old new merged : List α} (h : merged=new++old)
    (initial more : List α) :
    (new++(more++(old++initial))).Perm ((merged++more)++initial) := by
  rw [h]
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [←List.append_assoc,←List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem capped_perm {a b : List (Fin w×Nat)} (h : a.Perm b) (y) :
    forestLoad a y=forestLoad b y := (h.map _).sum_nat

structure Ledger (w : Nat) where
  tips : List (Fin w×Nat)
  clip : List (Fin w×Nat)
  aux : List (Fin w×Nat)
  sel : List (Fin w×Nat)

namespace Ledger
def add (L R : Ledger w) : Ledger w :=
  ⟨L.tips++R.tips,L.clip++R.clip,L.aux++R.aux,L.sel++R.sel⟩

def ban (L : Ledger w) (n d p m : Nat) :=
  busyForest L.tips (tipStop n)++busyForest L.clip (qStop d)++(Meter.mk L.aux L.sel).ban p m

structure Caps (L : Ledger w) (n d p m k : Nat) : Prop where
  tip : ∀ y,forestLoad L.tips y≤tipStop n+k/2
  clip : ∀ y,forestLoad L.clip y≤qStop d+qStop d
  aux : ∀ y,forestLoad L.aux y≤1000*p+101*p
  sel : ∀ y,forestLoad L.sel y≤400000*m+10021*m

structure Balance (L : Ledger w) (n d p m k b h t : Nat) : Prop extends L.Caps n d p m k where
  tipsSum : mass L.tips Prod.snd+4*n*d≤tipStop n*(h/100)+4*n*t
  clipSum : mass L.clip Prod.snd≤2*(t*b)
  auxSum : mass L.aux Prod.snd≤101*p*t
  selSum : mass L.sel Prod.snd≤10021*m*t

variable {L R O : Ledger w} {n d p m k b h t : Nat}
theorem ban_bound (B : L.Balance n d p m k b h t) (npos : 100*10^100≤n)
    (pp : 10^50<p) (mp : 0<m) (pd : p≤20*d) (scale : 10^108*(d+b)≤h)
    (done : t≤d) : 100*(L.ban n d p m).length≤2*h+100*d := by
  have C : (Meter.mk L.aux L.sel).Valid p m t := ⟨B.auxSum,B.selSum,B.aux,B.sel⟩
  have prices := Nat.le_trans (C.length (by omega) mp) done
  have tips := busyForest_count L.tips (tipStop n)
  have s := B.tipsSum
  have z := Nat.mul_le_mul_left (4*n) done
  have tip := Nat.le_of_mul_le_mul_left (show tipStop n*(busyForest L.tips (tipStop n)).length≤
    tipStop n*(h/100) by omega) (Nat.div_pos npos (by decide))
  have bound := Nat.le_trans (busyForest_count L.clip (qStop d)) B.clipSum
  have a : d≤2*10^12*(qStop d) := by unfold qStop;omega
  have a' : 100*(busyForest L.clip (qStop d)).length≤h := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<d by omega)
    calc
      _ ≤ (2*10^12*(qStop d))*(100*(busyForest L.clip (qStop d)).length) := Nat.mul_le_mul_right _ a
      _ = (100*(2*10^12))*(qStop d*(busyForest L.clip (qStop d)).length) := by ac_rfl
      _ ≤ (100*(2*10^12))*(2*(d*b)) := Nat.mul_le_mul_left _ (Nat.le_trans bound
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ done)))
      _ = d*((100*(2*10^12))*(2*b)) := by ac_rfl
      _ ≤ d*h := Nat.mul_le_mul_left _ (by omega)
  rw [ban,List.length_append,List.length_append]
  omega

noncomputable def freshCharge {live : List (Fin T.order)} (P : PartialEmbedding T.graph A live)
    (W : List (Fin w)) (d : Nat) (root : Fin T.order) (aux sel : List (Fin T.order)) : Ledger w :=
  ⟨prepay P W (tipCount T),prepay P W (clipped T d),prepay P W (childFee T root aux),
    prepay P W (childFee T root sel)⟩

structure Perm (L R : Ledger w) : Prop where
  tip : L.tips.Perm R.tips
  clip : L.clip.Perm R.clip
  aux : L.aux.Perm R.aux
  sel : L.sel.Perm R.sel

theorem Caps.perm (C : L.Caps n d p m k) (eq : L.Perm R) : R.Caps n d p m k :=
  ⟨fun y => (capped_perm eq.tip y) ▸ C.tip y,
   fun y => (capped_perm eq.clip y) ▸ C.clip y,
   fun y => (capped_perm eq.aux y) ▸ C.aux y,
   fun y => (capped_perm eq.sel y) ▸ C.sel y⟩

theorem resume_perm (keep : ∀ u∈first,H.image u=F.image u) (W : List (Fin w)) (d : Nat)
    (root : Fin T.order) (aux sel : List (Fin T.order)) (initial more : Ledger w) :
    ((freshCharge (delta H) W d root aux sel).add
      (more.add ((freshCharge F W d root aux sel).add initial))).Perm
      (((freshCharge H W d root aux sel).add more).add initial) :=
  ⟨regroup (prepay_splice F H keep _) _ _,regroup (prepay_splice F H keep _) _ _,
   regroup (prepay_splice F H keep _) _ _,regroup (prepay_splice F H keep _) _ _⟩

structure Account (T : Tree) (live aux sel : List (Fin T.order)) (n p m b k : Nat) : Prop where
  nd : live.Nodup
  inc : live⊆T.coreLabels
  size : 2≤T.size
  fit : T.size≤4*n
  total : T.coreGraph.edges.length≤b
  charge : ∀ u∈live,tipCount T u≤k/2
  andist : aux.Nodup
  sndist : sel.Nodup
  asum : mass aux (tipCount T)≤101*p
  ssum : mass sel (tipCount T)≤10021*m

variable {live aux sel : List (Fin T.order)} (P : PartialEmbedding T.graph A live)

theorem Caps.step (root : Fin T.order) (a : Account T live aux sel n p m b k)
    (c : L.Caps n d p m k)
    (ok : ∀ u∈live,P.image u∈W→P.image u∉L.ban n d p m) :
    ((freshCharge P W d root aux sel).add L).Caps n d p m k := by
  constructor
  · exact cost_advance P (tipCount T) _ _ _ a.nd c.tip (fun u h _ => a.charge u h)
      (fun u h y hit => ok u h y (by simp [ban,hit]))
  · exact cost_advance P (clipped T d) _ _ _ a.nd c.clip (fun _ _ _ => Nat.min_le_right _ _)
      (fun u h y hit => ok u h y (by simp [ban,hit]))
  · exact prepay_advance P W _ _ _ a.nd root aux a.andist c.aux a.asum
      (fun u h y hit => ok u h y (by simp [ban,Meter.ban,hit]))
  · exact prepay_advance P W _ _ _ a.nd root sel a.sndist c.sel a.ssum
      (fun u h y hit => ok u h y (by simp [ban,Meter.ban,hit]))


structure Cost (L : Ledger w) (n p m b t : Nat) : Prop where
  tipsSum : mass L.tips Prod.snd≤4*n*t
  clipSum : mass L.clip Prod.snd≤2*(t*b)
  auxSum : mass L.aux Prod.snd≤101*p*t
  selSum : mass L.sel Prod.snd≤10021*m*t

theorem Cost.add (root : Fin T.order) (a : Account T live aux sel n p m b k)
    (c : R.Cost n p m b t) : ((freshCharge P W d root aux sel).add R).Cost n p m b (t+1) := by
  have x := c.tipsSum
  have y := c.clipSum
  have z := c.auxSum
  have s := c.selSum
  constructor <;> simp only [freshCharge,Ledger.add,mass_append_exact,Nat.mul_succ,Nat.add_mul,Nat.one_mul]
  · have cost : mass (prepay P W (tipCount T)) Prod.snd≤4*n :=
      Nat.le_trans (portion_mass P a.nd a.inc a.size) a.fit
    omega
  · have cost := Nat.le_trans (clipped_mass (W:=W) P a.nd a.inc d) (Nat.mul_le_mul_left 2 a.total)
    omega
  · have cost := Nat.le_trans (prepay_mass P W a.nd root aux a.andist) a.asum
    omega
  · have cost := Nat.le_trans (prepay_mass P W a.nd root sel a.sndist) a.ssum
    omega

theorem Cost.join {u : Nat} (c : R.Cost n p m b t) (i : L.Balance n d p m k b h u)
    (caps : (R.add L).Caps n d p m k) : (R.add L).Balance n d p m k b h (u+t) := by
  refine ⟨caps,?_,?_,?_,?_⟩ <;> simp only [Ledger.add,mass_append_exact,Nat.mul_add,Nat.add_mul]
  · have := c.tipsSum;have := i.tipsSum;omega
  · have := c.clipSum;have := i.clipSum;omega
  · have := c.auxSum;have := i.auxSum;omega
  · have := c.selSum;have := i.selSum;omega

end Ledger
end BHPT.SmallCore.Regular.Layout.SpreadMarch
