module
public import BHPT.SmallCoreHeavyRoster

@[expose] public section

/-! The nonsampled concentrated-block reserve uses original residual
leaf copies. Each heavy coordinate yields literal disjoint perfect
matchings, with one contribution from every guest and every host. -/
namespace BHPT.SmallCore.Heavy

open BipartiteCopies

variable {b r p : Nat} (G : BipartiteCopies b b p) (size : 2^r≤b)

def roleCopies (i : Fin b) (j : Fin r) : List (Fin p) :=
  (List.finRange p).filter fun e => decide (G.left e=i ∧ G.right e=translated size i j)

theorem roleCopies_mem (i : Fin b) (j : Fin r) (e : Fin p) :
    e∈roleCopies G size i j ↔ G.left e=i ∧ G.right e=translated size i j := by
  simp [roleCopies]

structure Capacities where
  k : Fin r→Nat
  fits : ∀ i j,k j≤(roleCopies G size i j).length

namespace Capacities
variable {G size} (A : Capacities G size)

def actual (i : Fin b) (j : Fin r) (z : Fin (A.k j)) : Fin p :=
  (roleCopies G size i j).get ⟨z.val,Nat.lt_of_lt_of_le z.isLt (A.fits i j)⟩

theorem actual_endpoints (i : Fin b) (j : Fin r) (z : Fin (A.k j)) :
    G.left (A.actual i j z)=i ∧ G.right (A.actual i j z)=translated size i j :=
  (roleCopies_mem G size i j _).mp (List.mem_iff_get.mpr ⟨_,rfl⟩)

theorem actual_inj (i : Fin b) (j : Fin r) {a c : Fin (A.k j)}
    (same : A.actual i j a=A.actual i j c) : a=c := by
  have h : (roleCopies G size i j).Nodup := (List.nodup_finRange p).filter _
  apply Fin.ext
  apply h.getElem_inj.mp
  simpa only [actual,List.get_eq_getElem] using same

abbrev Key := (j : Fin r)×Fin (A.k j)

def keyCodes : List (Fin r × Nat) := slotsFor (List.finRange r) A.k

def toKey (a : {q // q∈A.keyCodes}) : A.Key :=
  ⟨a.val.1,⟨a.val.2,((mem_slotsFor ..).mp a.property).2⟩⟩

def keyList : List A.Key := A.keyCodes.attach.map A.toKey

theorem keyList_nodup : A.keyList.Nodup := by
  have codes : A.keyCodes.Nodup := slots_nodup _ _ (List.nodup_finRange _)
  have attached : A.keyCodes.attach.Nodup := by
    have h : (A.keyCodes.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
    exact List.Pairwise.of_map Subtype.val (fun _ _ ne e => ne (congrArg Subtype.val e)) h
  apply List.pairwise_map.mpr
  apply attached.imp
  intro a c ne same
  apply ne
  apply Subtype.ext
  exact congrArg (fun q : A.Key => (q.1,q.2.val)) same

theorem keyList_length : A.keyList.length=mass (List.finRange r) A.k := by
  unfold keyList
  rw [List.length_map,List.length_attach]
  exact slots_length _ _

def layer (q : A.Key) : List (Fin p) :=
  (List.finRange b).map fun i => A.actual i q.1 q.2

theorem distinct_layers {a c : A.Key} {i j : Fin b}
    (eq : A.actual i a.1 a.2=A.actual j c.1 c.2) : i=j ∧ a=c := by
  have x := A.actual_endpoints i a.1 a.2
  have y := A.actual_endpoints j c.1 c.2
  have ij : i=j := x.1.symm.trans ((congrArg G.left eq).trans y.1)
  subst j
  have roles : a.1=c.1 := translate_role_inj size i (x.2.symm.trans ((congrArg G.right eq).trans y.2))
  cases a with
  | mk a₁ a₂ =>
    cases c with
    | mk c₁ c₂ =>
      change a₁=c₁ at roles
      subst c₁
      have slots : a₂=c₂ := A.actual_inj i a₁ eq
      subst c₂
      exact ⟨rfl,rfl⟩

theorem layer_nodup (q : A.Key) : (A.layer q).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp
    (fun ne eq => ne (A.distinct_layers eq).1))

theorem layer_left (q : A.Key) (i : Fin b) :
    (bucket (A.layer q) G.left i).length=1 := by
  have nd := (A.layer_nodup q).filter (fun e => decide (G.left e=i))
  have equiv (e : Fin p) :
      e∈bucket (A.layer q) G.left i ↔ e∈[A.actual i q.1 q.2] := by
    constructor
    · intro has
      have h := (mem_bucket ..).mp has
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h.1
      have jEq := (A.actual_endpoints j q.1 q.2).1.symm.trans h.2
      simp [jEq]
    · intro has
      have eEq := List.mem_singleton.mp has
      subst e
      exact (mem_bucket ..).mpr ⟨List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,
        (A.actual_endpoints i q.1 q.2).1⟩
  exact ((List.perm_ext_iff_of_nodup nd (by simp)).mpr equiv).length_eq

theorem layer_right (q : A.Key) (x : Fin b) :
    (bucket (A.layer q) G.right x).length=1 := by
  let i := owner size x q.1
  have maps : translated size i q.1=x := owner_maps size x q.1
  have nd := (A.layer_nodup q).filter (fun e => decide (G.right e=x))
  have equiv (e : Fin p) :
      e∈bucket (A.layer q) G.right x ↔ e∈[A.actual i q.1 q.2] := by
    constructor
    · intro has
      have h := (mem_bucket ..).mp has
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h.1
      have jEq := translate_owner_inj size q.1
        ((A.actual_endpoints j q.1 q.2).2.symm.trans (h.2.trans maps.symm))
      simp [jEq]
    · intro has
      have eEq := List.mem_singleton.mp has
      subst e
      exact (mem_bucket ..).mpr ⟨List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,
        (A.actual_endpoints i q.1 q.2).2.trans maps⟩
  exact ((List.perm_ext_iff_of_nodup nd (by simp)).mpr equiv).length_eq

theorem all_layers_distinct (Q : List A.Key) (nd : Q.Nodup) : (Q.flatMap A.layer).Nodup := by
  induction Q with
  | nil => exact List.nodup_nil
  | cons a Q ih =>
    have pair := List.nodup_cons.mp nd
    refine List.nodup_append.mpr ⟨A.layer_nodup a,ih pair.2,?_⟩
    intro e em f fm eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp em
    obtain ⟨c,cMem,origin⟩ := List.mem_flatMap.mp fm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp origin
    have neq := (A.distinct_layers eq).2
    exact pair.1 (neq.symm ▸ cMem)

theorem all_left (K : List A.Key) (i : Fin b) :
    (bucket (K.flatMap A.layer) G.left i).length=K.length := by
  induction K with
  | nil => rfl
  | cons j K ih =>
    rw [List.flatMap_cons]
    simp only [bucket,List.filter_append,List.length_append,List.length_cons] at ih ⊢
    have one := A.layer_left j i
    change List.length ((A.layer j).filter (fun e => decide (G.left e=i)))=1 at one
    omega

theorem all_right (K : List A.Key) (i : Fin b) :
    (bucket (K.flatMap A.layer) G.right i).length=K.length := by
  induction K with
  | nil => rfl
  | cons j K ih =>
    rw [List.flatMap_cons]
    simp only [bucket,List.filter_append,List.length_append,List.length_cons] at ih ⊢
    have one := A.layer_right j i
    change List.length ((A.layer j).filter (fun e => decide (G.right e=i)))=1 at one
    omega

/-- The regular reserve is a list of actual residual original
copy IDs, already partitioned into the displayed role layers. -/
def nativeFactor : G.Factor
    (fun _ => mass (List.finRange r) A.k) (fun _ => mass (List.finRange r) A.k) where
  copies := A.keyList.flatMap A.layer
  unique := A.all_layers_distinct _ A.keyList_nodup
  leftExact := fun i => (A.all_left _ i).trans A.keyList_length
  rightExact := fun i => (A.all_right _ i).trans A.keyList_length

end Capacities
end BHPT.SmallCore.Heavy
