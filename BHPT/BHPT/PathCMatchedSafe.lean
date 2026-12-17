module
public import BHPT.PathCMatchedBinding

@[expose] public section

/-! Same-guest protection for all real matched jobs before any
routing. Their already installed pins are disjoint from previous
payment and all other matched addresses; diagonal heads are vacant
and lie on one matching. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore CPrecharge

variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {BP : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans BP} {A : Exterior C b} (S : Sweep A)

abbrev MatchIndex (L : SideLayout b) := Fin (S.diagonals L).length

def matchIndex (L : SideLayout b) (i : MatchIndex S L) : Fin b := (S.diagonals L).get i

theorem matchIndex_inj {i j : MatchIndex S L} (e : matchIndex S L i=matchIndex S L j) : i=j :=
  Fin.ext ((S.diag_nodup L).eq_of_getElem_eq i.isLt j.isLt e)

structure MatchedMenus (S : Sweep A) (L : SideLayout b)
    (raw : Fin m→Fin (hostOrder b)→Bool) where
  menus : MatchIndex S L→Named A
  original : ∀ {i j},(menus i).addr=(menus j).addr→i=j
  unpaid : ∀ i,(menus i).addr∉S.before
  length : ∀ i,originalLength (menus i).addr=7
  raw_eq : ∀ i,(menus i).raw=(fun _ => S.afterFree L raw (menus i).addr.1)
  sites : ∀ i,(menus i).menu.fixed.map (menus i).menu.names=
    [leftEnd A (menus i).addr,L.left.toFun (matchIndex S L i),
      L.right.toFun (matchIndex S L i),rightEnd A (menus i).addr]
  held : ∀ i,(menus i).menu.heldEdges.Perm [L.arc (matchIndex S L i,matchIndex S L i)]
  heads : ∀ i,S.afterFree L raw (menus i).addr.1 (L.left.toFun (matchIndex S L i))=true ∧
    S.afterFree L raw (menus i).addr.1 (L.right.toFun (matchIndex S L i))=true
  away : ∀ i j,j∈(menus i).menu.fixed→(menus i).menu.names j≠L.special

namespace MatchedMenus
variable {S} {raw : Fin m→Fin (hostOrder b)→Bool} (K : MatchedMenus S L raw)

def siteList (i : MatchIndex S L) := (K.menus i).menu.fixed.map (K.menus i).menu.names

theorem no_old (i : MatchIndex S L) (x : Fin (hostOrder b)) (h : x∈K.siteList i) :
    ¬S.occupied (K.menus i).addr.1 x := by
  rw [siteList,K.sites] at h
  have e := S.unpaid_ends _ (K.unpaid i)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact e.1
  · exact ((S.afterFree_true raw _ _).mp (K.heads i).1).2.1
  · exact ((S.afterFree_true raw _ _).mp (K.heads i).2).2.1
  · exact e.2

theorem row_disjoint
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false) (i j : MatchIndex S L) (neq : i≠j)
    (row : (K.menus i).addr.1=(K.menus j).addr.1) (x : Fin (hostOrder b)) :
    x∈K.siteList i→x∈K.siteList j→False := by
  have apart : (K.menus i).addr≠(K.menus j).addr := fun e => neq (K.original e)
  let a := (K.menus i).addr
  let c := (K.menus j).addr
  have jj : matchIndex S L i≠matchIndex S L j := fun e => neq (matchIndex_inj S e)
  intro h k
  rw [siteList,K.sites] at h k
  change x∈[leftEnd A a,L.left.toFun (matchIndex S L i),L.right.toFun (matchIndex S L i),rightEnd A a] at h
  change x∈[leftEnd A c,L.left.toFun (matchIndex S L j),L.right.toFun (matchIndex S L j),rightEnd A c] at k
  have old (a : CropAddress C) (x) (h : x∈[leftEnd A a,rightEnd A a]) : raw a.1 x=false := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact closed _ _ ((C a.1).keeps_endpoints a.2).1
    · exact closed _ _ ((C a.1).keeps_endpoints a.2).2
  have fresh (i : MatchIndex S L) (x) (h : x∈[L.left.toFun (matchIndex S L i),L.right.toFun (matchIndex S L i)]) :
      raw (K.menus i).addr.1 x=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ((S.afterFree_true raw _ _).mp (K.heads i).1).1
    · exact ((S.afterFree_true raw _ _).mp (K.heads i).2).1
  have old2 (a c : CropAddress C) (row : a.1=c.1) (x)
      (h : x∈[leftEnd A a,rightEnd A a]) (k : x∈[leftEnd A c,rightEnd A c]) : a=c := by
    obtain ⟨a,p⟩ := a
    obtain ⟨c,q⟩ := c
    change a=c at row
    subst c
    change x∈[OddActual.image A a (p,false),OddActual.image A a (p,true)] at h
    change x∈[OddActual.image A a (q,false),OddActual.image A a (q,true)] at k
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h k
    rcases h with h|h <;> rcases k with k|k <;>
      exact congrArg (Sigma.mk a) (congrArg Prod.fst (OddActual.image_inj A a (h.symm.trans k)))
  have fresh2 (h : x∈[L.left.toFun (matchIndex S L i),L.right.toFun (matchIndex S L i)])
      (k : x∈[L.left.toFun (matchIndex S L j),L.right.toFun (matchIndex S L j)]) : False := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h k
    rcases h with h|h <;> rcases k with k|k
    · exact jj (L.left.injective (h.symm.trans k))
    · exact L.separate _ _ (h.symm.trans k)
    · exact L.separate _ _ (k.symm.trans h)
    · exact jj (L.right.injective (h.symm.trans k))
  have split {l r : Fin (hostOrder b)} {i : Fin b} (h :
      x∈[l,L.left.toFun i,L.right.toFun i,r]) :
      x∈[l,r] ∨ x∈[L.left.toFun i,L.right.toFun i] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    rcases h with h|h|h|h
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl (.inr h)
  rcases split h with h|h <;> rcases split k with k|k
  · exact apart (old2 _ _ row x h k)
  · exact Bool.noConfusion ((fresh j x k).symm.trans (show raw (K.menus j).addr.1 x=false from row ▸ old a x h))
  · exact Bool.noConfusion ((fresh i x h).symm.trans (show raw (K.menus i).addr.1 x=false from row.symm ▸ old c x k))
  · exact fresh2 h k

noncomputable def rowHeld (i : Fin m) : List (Fin (hostOrder b)) :=
  ((List.finRange (S.diagonals L).length).filter
    (fun j => (K.menus j).addr.1==i)).flatMap K.siteList

theorem mem_rowHeld {i : Fin m} {x : Fin (hostOrder b)} :
    x∈K.rowHeld i ↔ ∃ j,(K.menus j).addr.1=i ∧ x∈K.siteList j := by
  simp only [rowHeld,List.mem_flatMap,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq]

noncomputable def mask (i : MatchIndex S L)
    (p : Fin (originalLength (K.menus i).addr+1)) (x : Fin (hostOrder b)) : Bool :=
  (K.menus i).raw p x && decide (x∉K.rowHeld (K.menus i).addr.1)

theorem mask_sub (i) (p) (x) (h : K.mask i p x=true) : (K.menus i).raw p x=true :=
  (Bool.and_eq_true_iff.mp h).1

theorem stays_live (i : MatchIndex S L) : (K.menus i).menu.heldEdges⊆S.remainder.edges := by
  intro e h
  have h := (K.held i).subset h
  rw [List.mem_singleton.mp h]
  exact (S.diag_mem L _).mp (List.get_mem ..)

noncomputable def jobs (base : Nat) : List (Work S.remainder m) :=
  Named.residualWorks K.menus K.stays_live K.mask base

noncomputable def binding (base : Nat) (d : CropAddress C) :
    Binding A (S.liftWorks (K.jobs base)) :=
  Named.residualBinding K.menus K.stays_live K.mask base S.remainder_sub d K.original K.mask_sub

theorem job_next_safe (base : Nat) : S.NextSafe (K.jobs base) := by
  constructor
  · intro J h p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact K.no_old i _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro J h p x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have raw := K.mask_sub i p x hx
    rw [K.raw_eq i] at raw
    exact ((S.afterFree_true _ _ _).mp raw).2.1

theorem job_guards (base : Nat)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (A.image i x)=false) :
    (∀ J∈K.jobs base,∀ W∈K.jobs base,J≠W→J.guest=W.guest→
      ∀ i∈J.anchors.fixed,∀ j∈W.anchors.fixed,J.anchors.names i≠W.anchors.names j) ∧
    (∀ J∈K.jobs base,∀ W∈K.jobs base,J.guest=W.guest→
      ∀ i j,j∈W.anchors.fixed→J.free i (W.anchors.names j)=false) := by
  constructor
  · intro J hJ W hW neq row a ha c hc eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hJ
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hW
    apply K.row_disjoint closed i j (fun e => neq (e ▸ rfl)) row
      ((K.menus i).menu.names a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact List.mem_map.mpr ⟨c,hc,eq.symm⟩
  · intro J hJ W hW row a c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hJ
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hW
    have h : (K.menus j).menu.names c∈K.rowHeld (K.menus i).addr.1 :=
      K.mem_rowHeld.mpr ⟨j,row.symm,List.mem_map.mpr ⟨c,hc,rfl⟩⟩
    change ((K.menus i).raw a _ && decide ((K.menus j).menu.names c∉K.rowHeld (K.menus i).addr.1))=false
    simp [h]

theorem jobs_nodup (base : Nat) : (K.jobs base).Nodup := by
  unfold jobs Named.residualWorks
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange _).imp (fun ne e => ne (Fin.ext
    (Nat.add_left_cancel (congrArg Work.serial e))))

theorem jobs_length (base : Nat) : (K.jobs base).length=(S.diagonals L).length := by
  simp [jobs,Named.residualWorks]

theorem rowHeld_budget (a : Fin m) (r : Nat)
    (quota : ((List.finRange (S.diagonals L).length).countP (fun i => (K.menus i).addr.1==a))≤r) :
    (K.rowHeld a).length≤4*r := by
  unfold rowHeld
  rw [List.length_flatMap]
  have e : ∀ i : MatchIndex S L,(K.siteList i).length=4 := by
    intro i
    rw [siteList,K.sites]
    rfl
  rw [List.map_congr_left (fun i _ => e i),DegreeLedger.sum_map_const]
  rw [←List.countP_eq_length_filter,Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right 4 quota) (Nat.le_of_eq (Nat.mul_comm r 4))

end MatchedMenus
end BHPT.PathCase.StageG
