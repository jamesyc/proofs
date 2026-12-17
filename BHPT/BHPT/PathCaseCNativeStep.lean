module
public import BHPT.PathCaseCPrecharge

@[expose] public section

/-! Literal C sweep step. Every paid or other-reserved edge is
unavailable for a fresh path edge. The true newly used sites are
charged to the busy-host or current-guest avoidance lists. -/

namespace BHPT.PathCase
open BHPT.SmallCore

namespace PathMenu
private theorem c_mask_edits (good : Fin v→Bool) (ban : List (Fin v)) :
    edits (List.finRange v) good (fun x => good x && !decide (x∈ban)) ≤ ban.length := by
  unfold edits
  rw [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro x hx
  have h := (List.mem_filter.mp hx).2
  by_cases g : good x <;> by_cases b : x∈ban <;> simp [g,b] at h ⊢

theorem eligibility_local_debit {k v : Nat} (G : Graph v) (Paid : List (Edge v))
    (good : Fin (k+1)→Fin v→Bool) (ban : List (Fin v))
    (d : Nat) (i : Fin (k+1)) (Y : List (Fin v)) (cap : ∀ x∈Y,edgeIncidence x Paid≤d) :
    (eligible G good i Y).length≤
      (eligible (GraphRemainder G Paid)
        (fun i x => good i x && !decide (x∈ban)) i Y).length+ban.length+Y.length*d := by
  let R := GraphRemainder G Paid
  let P : List ((Fin v→Bool) × (Fin v→Bool)) :=
    (good i,(fun x => good i x && !decide (x∈ban))) ::
      Y.map (fun y => (AdjBit G y,AdjBit R y))
  have flip {H : Graph v} (x y : Fin v) : AdjBit H x y=AdjBit H y x := by
    apply Bool.eq_iff_iff.mpr
    rw [adjBit_true,adjBit_true]
    exact ⟨H.adj_symm,H.adj_symm⟩
  have p₁ : condition (P.map Prod.fst)=(fun x => good i x&&Y.all (fun y => AdjBit G x y)) := by
    funext x
    simp only [P,condition,List.map_cons,List.all_cons,List.map_map,List.all_map,Function.comp_def]
    congr 1
    apply congrArg (List.all Y)
    funext y
    exact flip y x
  have p₂ : condition (P.map Prod.snd)=
      (fun x => (good i x&&!decide (x∈ban))&&Y.all (fun y => AdjBit R x y)) := by
    funext x
    simp only [P,condition,List.map_cons,List.all_cons,List.map_map,List.all_map,Function.comp_def]
    congr 1
    apply congrArg (List.all Y)
    funext y
    exact flip y x
  have h := (pattern_change (List.finRange v) P).1
  rw [p₁,p₂,List.countP_eq_length_filter,List.countP_eq_length_filter] at h
  have e := DegreeLedger.sum_map_le Y
    (fun y => edits (List.finRange v) (AdjBit G y) (AdjBit R y)) (fun _ => d)
    (fun y hy => Nat.le_trans (degree_edits G Paid y _ (List.nodup_finRange _)) (cap y hy))
  rw [DegreeLedger.sum_map_const,Nat.mul_comm] at e
  have bd : (P.map fun t => edits (List.finRange v) t.1 t.2).sum≤ban.length+Y.length*d := by
    simp only [P,List.map_cons,List.map_map,List.sum_cons,Function.comp_def]
    exact Nat.add_le_add (c_mask_edits _ _) e
  change (eligible G good i Y).length ≤
      (eligible (GraphRemainder G Paid) (fun i x => good i x && !decide (x∈ban)) i Y).length+
        (P.map fun t => edits (List.finRange v) t.1 t.2).sum at h
  omega

end PathMenu

namespace CPrecharge

variable {v g k : Nat} {G : Graph v}

def blocked (W : List (Entry G g)) (guest : Fin g) (heated : Nat)
    (ignore : List (Fin v)) : List (Fin v) :=
  (hot W heated++guestBan W guest)++ignore

/-- One actual prescribed path, debiting the old list and every
other reserve edge exactly once as a forbidden physical address.
Its own fixed edges are already witnessed in the current graph. -/
theorem push (W : List (Entry G g)) (extraPaid : List (Edge v))
    (a : Fin g) (fixed : List (Fin (k+1))) (dn : fixed.Nodup)
    (I : PartialEmbedding (PathMenu.line k)
      (GraphRemainder G (physical W++extraPaid)) fixed)
    (free : Fin (k+1)→Fin v→Bool) (ignore : List (Fin v))
    (cap fixedCap extraCap rowCap hotCap maxLen : Nat)
    (old : ∀ x,column (visits W) x≤cap+column (planned W) x)
    (fixedUse : ∀ x∉ignore,column (planned W) x≤fixedCap)
    (reserved : ∀ x∉ignore,edgeIncidence x extraPaid≤extraCap)
    (past : ∀ i∉fixed,∀ z∈fixed,(PathMenu.line k).Adj i z→I.image z∉ignore)
    (len : ∀ A∈W,A.length+1≤maxLen)
    (count : (W.filter fun p => p.guest==a).length≤rowCap)
    (budget : W.length*maxLen<(hotCap+1)*cap)
    (room : ∀ i∉fixed,∀ Y : List (Fin v),Y.Nodup→Y.length≤2→(∀ x∈Y,x∉ignore) →
        (k+1)+(hotCap+rowCap*maxLen+ignore.length)+2*(2*(cap+fixedCap)+extraCap)<
          (PathMenu.eligible G free i Y).length) :
    ∃ r : Run G k,
      (∀ i∈fixed,r.site i=I.image i) ∧
      (∀ i∉fixed,free i (r.site i)=true ∧ r.site i∉blocked W a cap ignore) ∧
      (∀ e∈r.edges,e∉physical W++extraPaid) ∧
      (∀ x,column (visits (⟨a,k,r,fixed⟩::W)) x≤cap+column (planned (⟨a,k,r,fixed⟩::W)) x) := by
  let Paid := physical W++extraPaid
  let Ban := blocked W a cap ignore
  let H := GraphRemainder G Paid
  let good (i : Fin (k+1)) (x : Fin v) := free i x && !decide (x∈Ban)
  have guard (i : Fin (k+1)) (x : Fin v) (h : good i x=true) : x∉ignore := by
    have e : x∉Ban := by simpa using (Bool.and_eq_true_iff.mp h).2
    exact fun hi => e (List.mem_append_right _ hi)
  have newRoom (i : Fin (k+1)) (hi : i∉fixed) (Y : List (Fin v))
      (yn : Y.Nodup) (yl : Y.length≤2) (yu : ∀ x∈Y,x∉ignore) :
      k+1<(PathMenu.eligible H good i Y).length := by
    let d := 2*(cap+fixedCap)+extraCap
    have pd x (hx : x∈Y) : edgeIncidence x Paid≤d := by
      rw [edgeIncidence_append]
      have a0 := paid_incidence W x
      have b0 := old x
      have b1 := fixedUse x (yu x hx)
      have b2 := reserved x (yu x hx)
      dsimp [d]
      omega
    have e := PathMenu.eligibility_local_debit G Paid free Ban d i Y pd
    have cap0 := hot_length W cap hotCap maxLen len budget
    have cap1 := guestBan_length W a rowCap maxLen len count
    have ban : Ban.length≤hotCap+rowCap*maxLen+ignore.length := by
      simp only [Ban,blocked,List.length_append]
      omega
    have b := room i hi Y yn yl yu
    have edt := Nat.mul_le_mul_right d yl
    change (PathMenu.eligible G free i Y).length≤
      (PathMenu.eligible H good i Y).length+Ban.length+Y.length*d at e
    change k+1+(hotCap+rowCap*maxLen+ignore.length)+2*d< _ at b
    omega
  obtain ⟨r,hr,ng⟩ := PathMenu.realize_clean H good ignore fixed dn I guard past newRoom
  have hsub : H.edges⊆G.edges := fun _ h => (Hall.mem_without.mp h).1
  let r' := r.lift hsub
  have inside i (hi : i∉fixed) : free i (r'.site i)=true ∧ r'.site i∉Ban := by
    change free i (r.site i)=true ∧ r.site i∉Ban
    have rH := Bool.and_eq_true_iff.mp (ng i hi)
    exact ⟨rH.1,by simpa using rH.2⟩
  refine ⟨r',hr,inside,?_,?_⟩
  · intro e he
    have h := r.edges_sub (show e∈r.edges from (r.lift_edges hsub) ▸ he)
    exact (Hall.mem_without.mp h).2
  · apply site_charge W ⟨a,k,r',fixed⟩ cap old
    intro i hi
    have f := (inside i hi).2
    change column (visits W) (r'.site i)<cap
    apply Classical.byContradiction
    intro z
    have hotMem : r'.site i∈hot W cap :=
      List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by omega)⟩
    exact f (List.mem_append_left _ (List.mem_append_left _ hotMem))

end CPrecharge
end BHPT.PathCase
