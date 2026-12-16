module
public import Pivot.Chain.Twin
public import Pivot.Chain.Erase

/-! # A marked horizontal edge in the two-exit listing

For Proposition 4.1(1) and §§5.1, 6, the interface is a marked edge
in `K e`, not a prescribed position for that edge in the listing.
Only a repeated copy of the closing choice needs to be removed here.
Every mark produced by the two-colour argument has the true exit at
the opposite end, so it survives restoration of all closing copies.
-/
@[expose] public section
namespace Pivot.Ring
open Line
variable {k : Nat} (P : Ring k)

/-- All terminals but the two designated exits are forbidden. -/
def TwoExits (e : Nat) := ∀ i a, Exit P.G i a →
  (i = 0 ∧ a = P.a) ∨ (i = Fin.last k ∧ a = e)

def MarkAt (e : Nat) := ∃ x y, P.K e x ∧ P.K e y ∧ Marked P.G.Valid Flip P.l P.E x y

theorem close_not_left :
    P.G.head (Fin.last k) (P.l (Fin.last k)) ≠ some 0 := by
  have size := P.size
  rw [(P.left _).2]
  simp [leftHead,show 0 < k by omega,Fin.ext_iff]; omega

theorem close_head : P.G.head (Fin.last k) (P.c (Fin.last k)) = some 0 :=
  (P.closing _ rfl).2

theorem head_ne (i : Fin (k+1)) : P.G.head i (P.l i) ≠ P.G.head i (P.c i) := by
  by_cases lt : i.val + 1 < k+1
  · have size := P.size
    rw [(P.left _).2,(P.forward _ lt).2]
    exact left_right_ne (by omega)
  · have it : i = Fin.last k := Fin.ext (by simp; omega)
    rw [it,P.close_head]; exact P.close_not_left

theorem hasJump_erase {i b hl hc} (ha : HasJump P.G)
    (copy : ∃ a ∈ P.G.labels i, a ≠ b ∧ P.G.head i a = P.G.head i b) :
    HasJump (P.erase i b hl hc).G := by
  obtain ⟨j,t,lt,d,hd,eq⟩ := ha
  refine ⟨j,t,lt,?_⟩
  by_cases e : j = i ∧ d = b
  · obtain ⟨rfl,rfl⟩ := e
    obtain ⟨a,ma,ne,he⟩ := copy
    exact ⟨a,(P.erase_mem _ _).mpr ⟨ma,fun _ => ne⟩,he.trans eq⟩
  · exact ⟨d,(P.erase_mem _ _).mpr ⟨hd,fun r s => e ⟨r,s⟩⟩,eq⟩

private theorem distinct_close
    (h : ∀ j, j ≤ k+1 → H j) {e} (he : P.LastExit e) (only : P.TwoExits e)
    (jump : HasJump P.G)
    (unique : ∀ a ∈ P.G.labels (Fin.last k), P.G.head (Fin.last k) a = some 0 →
      a = P.c (Fin.last k)) : P.MarkAt e := by
  cases k with
  | zero => have := P.size; omega
  | succ g =>
    have ends : OnlyEnds P.G P.l (P.ray e) := by
      intro i a ha
      rcases only i a ha with ⟨rfl,eq⟩ | ⟨rfl,eq⟩
      · exact .inl ⟨rfl,eq⟩
      · exact .inr ⟨rfl,eq.trans (P.ray_last e).symm⟩
    exact Two.listing ⟨P,e,he,ends,unique,jump,h⟩

theorem markedJumpCore (h : ∀ j, j ≤ k+1 → H j) {e} (he : P.LastExit e)
    (only : P.TwoExits e) (jump : HasJump P.G) : P.MarkAt e := by
  let i := Fin.last k
  suffices ∀ (n : Nat) (labels : List Nat), labels.length ≤ n →
      (∀ b, b ∈ P.G.labels i → b ∈ labels) → P.MarkAt e from
    this _ (P.G.labels i) (Nat.le_refl _) (fun _ b => b)
  intro n
  induction n generalizing P with
  | zero =>
    intro labels len cover
    have := List.length_pos_of_mem (cover _ (P.c_mem i))
    omega
  | succ n ih =>
    intro labels len cover
    by_cases dup : ∃ b ∈ P.G.labels i, P.G.head i b = some 0 ∧ b ≠ P.c i
    · obtain ⟨b,mb,eb,bc⟩ := dup
      have bl : b ≠ P.l i := by intro f; rw [f] at eb; exact P.close_not_left eb
      have be : e ≠ b := by
        intro f
        have ex := he.2
        rw [f] at ex
        have bad := ex.symm.trans eb
        contradiction
      let Q := P.erase i b bl bc
      have lastQ : Q.LastExit e := ⟨(P.erase_mem _ _).mpr ⟨he.1,fun _ => be⟩,he.2⟩
      have onlyQ : Q.TwoExits e :=
        fun j a ha => only j a ⟨((P.erase_mem _ _).mp ha.1).1,ha.2⟩
      have eq := P.close_head.trans eb.symm
      have jumpQ : HasJump Q.G := P.hasJump_erase jump ⟨_,P.c_mem i,Ne.symm bc,eq⟩
      have len' : (labels.erase b).length ≤ n := by
        rw [List.length_erase_of_mem (cover _ mb)]
        omega
      have cover' : ∀ c, c ∈ Q.G.labels i → c ∈ labels.erase b := by
        intro c hc
        obtain ⟨mc,ne⟩ := (P.erase_mem _ _).mp hc
        exact (List.mem_erase_of_ne (ne rfl)).mpr (cover _ mc)
      obtain ⟨x,y,hx,hy,p⟩ := ih Q lastQ onlyQ jumpQ (labels.erase b) len' cover'
      have lift : ∀ z, Q.K e z → P.K e z :=
        fun z hz => ⟨((P.erase_valid z).mp hz.1).1,hz.2⟩
      have safe : ∀ z, P.K e z → z i ≠ P.c i := by
        intro z hz
        have hk := P.size
        rw [hz.2 i (by simp [i]; omega),P.ray_last]
        intro f
        have ex := he.2
        rw [f,P.close_head] at ex
        contradiction
      refine ⟨x,y,lift _ hx,lift _ hy,?_⟩
      exact P.restore_away (hl := bl) (hc := bc) (P.c_mem i) mb (Ne.symm bc) eq
        (safe _ (lift _ hx)) (safe _ (lift _ hy)) p
    · exact P.distinct_close h he only jump (fun b mb eb =>
        Classical.byContradiction (fun neq => dup ⟨b,mb,eb,neq⟩))

/-- In particular a jump at the first position gives a horizontal mark.
No uniqueness of the interior steps is necessary. -/
theorem markedJump (h : ∀ j, j ≤ k+1 → H j) (e : Nat) (he : P.LastExit e)
    (only : ∀ i a, Exit P.G i a → (i = 0 ∧ a = P.a) ∨ (i = Fin.last k ∧ a = e))
    (t : Fin (k+1)) (ht : 1 < t.val)
    (jump : ∃ a ∈ P.G.labels 0, P.G.head 0 a = some t)
    (_simple : ∀ i : Fin (k+1), 0 < i.val → i.val < k →
      ∀ b ∈ P.G.labels i, P.G.head i b = rightHead i → b = P.c i ∨ i.val+1 = t.val) :
    ∃ x y, P.K e x ∧ P.K e y ∧ Marked P.G.Valid Flip P.l P.E x y :=
  P.markedJumpCore h he only ⟨0,t,ht,jump⟩

end Pivot.Ring
