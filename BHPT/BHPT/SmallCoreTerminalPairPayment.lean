module
public import BHPT.SmallCoreTerminalTiles

@[expose] public section

/-! Convert exact first-chunk partitions into full payment tables
using the native intact reserve on the opposite side. -/
namespace BHPT.SmallCore.BipartiteCopies
open Prescribed

variable {l b : Nat} {p : Fin l→Nat} (G : (i : Fin l)→BipartiteCopies b b (p i))
variable (L : Fin l→Fin l→Fin b→Fin b→Prop)
variable (forward backward : Fin l→List (Fin l)) (share : Fin l→Fin l→Nat)

structure Directions where
  fwd : ∀ i,(forward i).Nodup
  back : ∀ i,(backward i).Nodup
  opposite : ∀ i j,j∈forward i↔i∈backward j
  noBoth : ∀ i j,j∈forward i→j∈backward i→False


structure PaidRow (i : Fin l) where
  head : Fin (p i)→Fin l×Fin b
  sameGuest : ∀ e f,(G i).left e=(G i).left f→head e=head f→e=f
  sameTail : ∀ e f,(G i).right e=(G i).right f→head e=head f→e=f
  support : ∀ e,((head e).1∈forward i ∧ L i (head e).1 ((G i).right e) (head e).2) ∨
    ((head e).1∈backward i ∧ L (head e).1 i (head e).2 ((G i).right e))

variable {G L forward backward share}
def PaidRow.pays {i : Fin l} (Q : PaidRow G L forward backward i)
    (j : Fin l) (x y : Fin b) : Prop :=
  ∃ e,(G i).right e=x ∧ Q.head e=(j,y)

variable (Dir : Directions forward backward)
variable (tile : ∀ i j,j∈forward i→FirstTile (G i) (L i j) (share i j))

structure PaidWithTile (i : Fin l) extends PaidRow G L forward backward i where
  fwdPay : ∀ j (m : j∈forward i) x y,
    toPaidRow.pays j x y↔∃ e,(G i).right e=x ∧ (e,(j,y))∈((tile i j m).batch j).rows
  backPay : ∀ j (m : j∈backward i) x y,
    toPaidRow.pays j x y↔y∈(tile j i ((Dir.opposite j i).mpr m)).rest x

noncomputable def restStock (i j : Fin l) (x : Fin b) : List (Fin b) := by
  classical
  exact if m : j∈backward i then (tile j i ((Dir.opposite j i).mpr m)).rest x else []

theorem restStock_eq (i j : Fin l) (m : j∈backward i) (x : Fin b) :
    restStock Dir tile i j x=(tile j i ((Dir.opposite j i).mpr m)).rest x := by
  classical
  simp [restStock,m]

theorem author_row (i : Fin l) {k : Nat} (R : (G i).Reserve k)
    (room : mass (backward i) (fun j => share j i)≤k)
    (firstIds : (((forward i).attach.map
      (fun j => (tile i j.1 j.2).ids)).flatten).Perm (R.first (mass (backward i) (fun j => share j i)))) :
    Nonempty (PaidWithTile Dir tile i) := by
  let d := mass (backward i) (fun j => share j i)
  obtain ⟨c,support,onceG,onceT,cover⟩ := R.author_second (backward i) (Dir.back i)
    (restStock Dir tile i) (fun j => share j i) room
    (fun j m x => by rw [restStock_eq Dir tile i j m]; exact (tile j i ((Dir.opposite j i).mpr m)).rest_nd x)
    (fun j m x => by rw [restStock_eq Dir tile i j m]; exact (tile j i ((Dir.opposite j i).mpr m)).rest_ok x)
  let B : AddressBatch (G i) l := AddressBatch.second (R.second d) c onceG onceT
  let fast : {j // j∈forward i}→AddressBatch (G i) l :=
    fun j => (tile i j.1 j.2).batch j.1
  let banks := B::(forward i).attach.map fast
  have part : ((banks.map AddressBatch.ids).flatten).Perm (List.finRange (p i)) := by
    simp only [banks,List.map_cons,List.flatten_cons,List.map_map]
    exact (firstIds.append_left (R.second d)).trans (R.exact_split d)
  have secondHead (a : Fin B.ids.length) : (B.addresses a).1∈backward i := (support a).1
  have firstHead (j : {j // j∈forward i}) (a : Fin (fast j).ids.length) :
      ((fast j).addresses a).1=j.1 := rfl
  have split {C : AddressBatch (G i) l} (bm : C∈banks) :
      C=B ∨ ∃ j : {j // j∈forward i},C=fast j := by
    rcases List.mem_cons.mp bm with a|a
    · exact Or.inl a
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp a
      exact Or.inr ⟨j,rfl⟩
  have fastMem (j : {j // j∈forward i}) : fast j∈banks :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_attach _ _,rfl⟩)
  have sep : ∀ X∈banks,∀ Y∈banks,∀ a b,(X.addresses a).1=(Y.addresses b).1→X=Y := by
    intro X Xm Y Ym a b h
    rcases split Xm with rfl|⟨j,rfl⟩ <;> rcases split Ym with rfl|⟨j',rfl⟩
    · rfl
    · exact False.elim (Dir.noBoth i j'.1 j'.2 ((h.trans (firstHead j' b)) ▸ secondHead a))
    · exact False.elim (Dir.noBoth i j.1 j.2 ((h.symm.trans (firstHead j a)) ▸ secondHead b))
    · exact congrArg fast (Subtype.ext ((firstHead j a).symm.trans (h.trans (firstHead j' b))))
  obtain ⟨J⟩ := AddressBatch.join banks part sep
  have supportedBack (e : Fin (p i)) (a : Fin l×Fin b) (pay : (e,a)∈B.rows) :
      a.1∈backward i ∧ a.2∈restStock Dir tile i a.1 ((G i).right e) := by
    obtain ⟨r,ids,address⟩ := AddressBatch.mem_rows.mp pay
    change (R.second d).get r=e at ids
    change c r=a at address
    have H := support r
    change (c r).1∈backward i ∧ (c r).2∈restStock Dir tile i (c r).1 ((G i).right ((R.second d).get r)) at H
    simpa only [ids,address] using H
  let paid : PaidRow G L forward backward i :=
    ⟨J.head,J.sameGuest,J.sameTail,fun e => by
      obtain ⟨C,Cm,em⟩ := (AddressBatch.mem_joined J e (J.head e)).mp rfl
      rcases split Cm with rfl|⟨j,rfl⟩
      · have H := supportedBack e (J.head e) em
        exact Or.inr ⟨H.1,((second_heads_mem _ _).mp
          ((restStock_eq Dir tile i _ H.1 _) ▸ H.2)).1⟩
      · obtain ⟨q,safe⟩ := (tile i j.1 j.2).batch_legal j.1 em
        exact Or.inl ⟨q.symm ▸ j.2,q.symm ▸ safe⟩⟩
  refine ⟨⟨paid,?_,?_⟩⟩
  · intro j jm x y
    constructor
    · rintro ⟨e,eq,a⟩
      obtain ⟨C,Cm,em⟩ := (AddressBatch.mem_joined J e (j,y)).mp a
      rcases split Cm with rfl|⟨jj,rfl⟩
      · exact False.elim (Dir.noBoth i j jm (supportedBack e (j,y) em).1)
      · have h := ((tile i jj.1 jj.2).batch_legal jj.1 em).1
        have eq' : (⟨j,jm⟩ : {j // j∈forward i})=jj := Subtype.ext h
        change (e,(j,y))∈(fast jj).rows at em
        rw [←eq'] at em
        exact ⟨e,eq,em⟩
    · rintro ⟨e,eq,em⟩
      exact ⟨e,eq,(AddressBatch.mem_joined J e (j,y)).mpr ⟨fast ⟨j,jm⟩,fastMem _,em⟩⟩
  · intro j jm x y
    constructor
    · rintro ⟨e,eq,a⟩
      obtain ⟨C,Cm,em⟩ := (AddressBatch.mem_joined J e (j,y)).mp a
      rcases split Cm with rfl|⟨jj,rfl⟩
      · have H := (supportedBack e (j,y) em).2
        rw [eq,restStock_eq Dir tile i j jm] at H
        exact H
      · have h := ((tile i jj.1 jj.2).batch_legal jj.1 em).1
        change j=jj.1 at h
        exact False.elim (Dir.noBoth i j (h.symm ▸ jj.2) jm)
    · intro ym
      have H : y∈restStock Dir tile i j x := by
        rw [restStock_eq Dir tile i j jm]
        exact ym
      obtain ⟨a,r,s⟩ := cover x j y jm H
      have em : ((R.second d).get a,(j,y))∈B.rows :=
        AddressBatch.mem_rows.mpr ⟨a,rfl,s⟩
      exact ⟨_,r,(AddressBatch.mem_joined J _ _).mpr ⟨B,List.mem_cons_self,em⟩⟩

end BHPT.SmallCore.BipartiteCopies
