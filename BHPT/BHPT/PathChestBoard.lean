module
public import BHPT.PathChestRect

@[expose] public section

/-! Canonical full untrimmed graph for one selected fibre. -/
namespace BHPT.PathCase
open SmallCore
variable {b j n : Nat} {C : Chest b j} {L : List (Triangle b)}
    {z : Fin b}

theorem enumerate_at {α : Type} (L : List α) (h : L.length = n) :
    ∃ f : Fin n → α, (List.finRange n).map f = L := by
  subst n
  exact ⟨L.get,complete_index L⟩

theorem indexed_injective {α : Type} {f : Fin n → α}
    (h : ((List.finRange n).map f).Nodup) {u v : Fin n} (e : f u = f v) :
    u = v := key_injective h (List.mem_finRange u) (List.mem_finRange v) e

theorem indexed_sub {α : Type} {f : Fin n → α}
    (h : ((List.finRange n).map f).Nodup) {X : List (Fin n)} (x : X.Nodup) :
    (X.map f).Nodup :=
  nodup_key x fun _ _ _ _ g => indexed_injective h g

namespace Chest

def ready (C : Chest b j) (t : Triangle b) (g : Fin j) : Bool :=
  C.freeMinus g t.x && C.freePlus g t.y

def compat (C : Chest b j) (t : Triangle b) (a : Fin j × Fin b) : Bool :=
  C.ready t a.1

structure Board (C : Chest b j) (L : List (Triangle b)) (z : Fin b) (n : Nat) where
  row : Fin n → Triangle b
  col : Fin n → Fin j × Fin b
  rows : (List.finRange n).map row = fibre L z
  cols : (List.finRange n).map col = C.jobs z

theorem Physical.board (P : C.Physical L) (z : Fin b) :
    Nonempty (C.Board L z (C.jobs z).length) := by
  obtain ⟨f,h⟩ := enumerate_at (fibre L z) (P.fibre_size z)
  exact ⟨⟨f,(C.jobs z).get,h,complete_index _⟩⟩

namespace Board

variable (B : C.Board L z n)

def tiles : List (Fin n × Fin n) :=
  Rect.links (fun x y => C.compat (B.row x) (B.col y))
    (List.finRange n) (List.finRange n)

theorem distinct : B.tiles.Nodup := Rect.nodup _ (List.nodup_finRange _) (List.nodup_finRange _)

def indices : BipartiteCopies n n B.tiles.length where
  left e := (B.tiles.get e).1
  right e := (B.tiles.get e).2

theorem row_mem (x : Fin n) : B.row x ∈ fibre L z := by
  rw [←B.rows]; exact List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩

theorem col_mem (x : Fin n) : B.col x ∈ C.jobs z := by
  rw [←B.cols]; exact List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩

theorem row_nd (P : C.Physical L) : ((List.finRange n).map B.row).Nodup := by
  rw [B.rows]
  exact P.nodup.filter _

theorem col_nd : ((List.finRange n).map B.col).Nodup := by
  rw [B.cols]
  exact C.pending_nodup.filter _

def assign (e : Fin B.tiles.length) : Diamond b j :=
  (B.row (B.indices.left e)).atRow (B.col (B.indices.right e)).1

theorem task (e : Fin B.tiles.length) : (B.assign e).req = B.col (B.indices.right e) := by
  refine Prod.ext rfl ?_
  exact (mem_fibre.mp (B.row_mem _)).2.trans (mem_jobs.mp (B.col_mem _)).2.symm

theorem legal (e : Fin B.tiles.length) :
    C.openSlot [] (B.assign e).physical (B.assign e).req := by
  have h : C.compat (B.row (B.indices.left e)) (B.col (B.indices.right e)) = true :=
    (Rect.mem_links.mp (List.get_mem B.tiles e)).2.2
  obtain ⟨m,p⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨rfl,m,p,by simp,by simp⟩

def net (P : C.Physical L) : C.Net L z [] n B.tiles.length where
  graph := B.indices
  row := B.row
  col := B.col
  rows := by rw [B.rows]
  cols := by rw [B.cols]
  link := B.assign
  left _ := rfl
  right := B.task
  openLink := B.legal
  unique e f h := by
    have l : B.row (B.indices.left e) = B.row (B.indices.left f) :=
      congrArg Diamond.physical h
    have r : B.col (B.indices.right e) = B.col (B.indices.right f) := by
      rw [←B.task,←B.task,h]
    have t : B.tiles.get e = B.tiles.get f := Prod.ext
      (indexed_injective (B.row_nd P) l) (indexed_injective B.col_nd r)
    exact Fin.ext (B.distinct.getElem_inj.mp t)

theorem rectangle_le (P : C.Physical L) (X Y : List (Fin n))
    (xn : X.Nodup) (_yn : Y.Nodup) :
    (Rect.links C.compat (X.map B.row)
      ((((List.finRange n).filter fun i => decide (i ∉ Y))).map B.col)).length ≤
      (B.indices.crossing X Y).length := by
  let Y' := (List.finRange n).filter fun i => decide (i ∉ Y)
  have xnd := indexed_sub (B.row_nd P) xn
  have ynd := indexed_sub B.col_nd (show Y'.Nodup from (List.nodup_finRange _).filter _)
  let F := fun e => (B.row (B.indices.left e),B.col (B.indices.right e))
  have sub : Rect.links C.compat (X.map B.row) (Y'.map B.col) ⊆
      (B.indices.crossing X Y).map F := by
    intro r hr
    obtain ⟨hl,hy,ok⟩ := Rect.mem_links.mp hr
    obtain ⟨i,hi,ei⟩ := List.mem_map.mp hl
    obtain ⟨k,hk,ek⟩ := List.mem_map.mp hy
    have good : (i,k) ∈ B.tiles :=
      Rect.mem_links.mpr ⟨List.mem_finRange _,List.mem_finRange _,by change C.compat (B.row i) (B.col k) = true; rw [ei,ek]; exact ok⟩
    obtain ⟨e,he⟩ := List.mem_iff_get.mp good
    have a : B.indices.left e = i := congrArg Prod.fst he
    have d : B.indices.right e = k := congrArg Prod.snd he
    have kh := of_decide_eq_true (List.mem_filter.mp hk).2
    exact List.mem_map.mpr ⟨e,
      List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ⟨a ▸ hi,d ▸ kh⟩⟩,
      Prod.ext ((congrArg B.row a).trans ei) ((congrArg B.col d).trans ek)⟩
  have h := (Rect.nodup _ xnd ynd).length_le_of_subset sub
  rw [List.length_map] at h
  exact h

theorem room (P : C.Physical L) (u : Nat)
    (pre : Rect.Conditions C.compat (fibre L z) (C.jobs z) u) :
    CutRoom B.indices (2000*u) (2*(300*u)) := by
  intro X Y xn yn h
  let Y' := (List.finRange n).filter fun i => decide (i ∉ Y)
  have nz : (fibre L z).Nodup := P.nodup.filter _
  have nj : (C.jobs z).Nodup := C.pending_nodup.filter _
  have xnd := indexed_sub (B.row_nd P) xn
  have ynd := indexed_sub B.col_nd (show Y'.Nodup from (List.nodup_finRange _).filter _)
  have sx : X.map B.row ⊆ fibre L z := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact B.row_mem _
  have sy : Y'.map B.col ⊆ C.jobs z := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact B.col_mem _
  have ly : Y'.length = n - Y.length := complement_length _ yn
  have ny : Y.length ≤ n := by
    have hsub : Y ⊆ List.finRange n := fun _ _ => List.mem_finRange _
    simpa using yn.length_le_of_subset hsub
  have ln : (fibre L z).length = n := by rw [←B.rows]; simp
  have k := Rect.room nz nj (P.fibre_size z) pre _ _ xnd ynd sx sy
    (X.length-Y.length) (by rw [List.length_map,List.length_map,ly,ln]; omega) (by omega)
  rw [List.length_map,List.length_map,ly] at k
  exact Nat.le_trans k (B.rectangle_le P X Y xn yn)

end Board
end Chest
end BHPT.PathCase
