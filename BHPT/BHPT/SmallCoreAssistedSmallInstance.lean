module
public import BHPT.SmallCoreAssistedPeelJoin

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

/-- An advertised scalar tier sufficient for the actual small branch.
The inherited within-donor forbidden stock may be taken as the union
of its whole home cliques; the two explicit smallness checks on that
stock are then elementary. -/
def small_parameters (Q W : List (Fin w)) (n b d earlyCount : Nat)
    (Qnd : Q.Nodup) (Wnd : W.Nodup)
    (pal : ∀ x∈W,x∉Q)
    (groups : 9*d≤Q.length) (Qbig : 2000000≤Q.length)
    (qfit : Q.length≤W.length)
    (nPos : 0<n) (tiny : 600000000000000000*b≤n)
    (tinyW : b≤W.length/1000) (early : earlyCount≤W.length*(W.length/1000)) :
    IterationParameters Q W Q.length n b d where
  Qlen := rfl
  Qnd := Qnd
  Wnd := Wnd
  separated := pal
  groups := groups
  large := Qbig
  nPos := nPos
  startEdges := earlyCount
  startMass := 0
  startQW := 0
  donorThreshold := W.length/10
  donorPos := by omega
  donorBanCap := W.length/10
  panelDegree := W.length/1000
  massRate := by
    have dq : d*Q.length≤Q.length*Q.length := Nat.mul_le_mul_right _ (by omega)
    have a := Nat.mul_le_mul tiny dq
    simp only [Nat.mul_zero,Nat.zero_add]
    have id : 2000000000*(d*(100*b*(3000000*Q.length))) =
        (600000000000000000*b)*(d*Q.length) := by
      calc
        _ = (2000000000*100*3000000)*b*(d*Q.length) := by ac_rfl
        _ = _ := rfl
    rwa [id]
  donorRate := by
    let h := W.length
    let t := h/1000
    let s := h/10
    have dd : d≤h := by change d≤W.length; omega
    have x := Nat.add_le_add early (Nat.mul_le_mul dd tinyW)
    have le : 2*(earlyCount+d*b)≤4*h*t := by
      have z := Nat.mul_le_mul_left 2 x
      change 2*(earlyCount+d*b)≤2*(h*t+h*t) at z
      simpa only [←Nat.two_mul,←Nat.mul_assoc] using z
    have hs : h≤11*s := by change W.length≤11*(W.length/10); omega
    have ht : 44*t≤s := by change 44*(W.length/1000)≤W.length/10; omega
    have hi := Nat.mul_le_mul_right (4*t) hs
    have he : h*(4*t)=4*h*t := by ac_rfl
    have hf : (11*s)*(4*t)=s*(44*t) := by
      calc
        _ = s*((11*4)*t) := by ac_rfl
        _ = _ := rfl
    rw [he,hf] at hi
    exact Nat.le_trans le (Nat.le_trans hi (Nat.mul_le_mul_left s ht))
  panelRate := by
    have qp : Q.length≤2000*(W.length/1000) := by omega
    have bN : (100*(10^10+1)*2000)*b≤n :=
      Nat.le_trans (Nat.mul_le_mul_right b (by decide)) tiny
    have e := Nat.mul_le_mul_left (100*b*(10^10+1)) qp
    have i : (100*b*(10^10+1))*Q.length=100*b*((10^10+1)*Q.length) := by ac_rfl
    have j : (100*b*(10^10+1))*(2000*(W.length/1000))=
         ((100*(10^10+1)*2000)*b)*(W.length/1000) := by ac_rfl
    rw [i,j] at e
    simpa only [Nat.mul_zero,Nat.zero_add] using Nat.le_trans e (Nat.mul_le_mul_right _ bN)
  Wroom := by
    have dom : max (W.length/10+b) (W.length/1000)=W.length/10+b := Nat.max_eq_left (by omega)
    rw [dom]
    omega

theorem init_early_from_W {Q W : List (Fin w)} {E : List (Edge w)}
    (pal : ∀ x∈W,x∉Q) (onW : ∀ e∈E,onPanel W e) :
    (∀ e∈E,e∉(cliqueZone Q).edges) ∧ mass E (qCost Q)=0 ∧
    (∀ x∈Q,targetsInto E W x=[]) ∧ (∀ x∈W,targetsInto E Q x=[]) := by
  have off (e : Edge w) (em : e∈E) : e.low∉Q ∧ e.high∉Q :=
    ⟨pal _ (onW e em).1,pal _ (onW e em).2⟩
  refine ⟨fun e h v => (off e h).1 (clique_iff_onPanel.mp v).1,?_,?_,?_⟩
  · unfold mass
    rw [List.map_congr_left (g:=fun _ => 0) (fun e hm => by
      have o := off e hm
      simp [qCost,o.1,o.2])]
    simpa only [mass,Nat.zero_mul] using (mass_const E 0)
  · intro x hx
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨e,em,eq⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
    have z := List.mem_filter.mp em
    have atE : x=e.low ∨ x=e.high := of_decide_eq_true z.2
    exact atE.elim (fun t => (off e z.1).1 (t ▸ hx)) (fun t => (off e z.1).2 (t ▸ hx))
  · intro x _
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    have m := List.mem_filter.mp hy
    obtain ⟨e,em,eq⟩ := List.mem_map.mp m.1
    have z := List.mem_filter.mp em
    have o := off e z.1
    have atE : x=e.low ∨ x=e.high := of_decide_eq_true z.2
    have yq : y∈Q := of_decide_eq_true m.2
    by_cases h : x=e.low
    · have t : y=e.high := by simpa [other,h] using eq.symm
      exact o.2 (t ▸ yq)
    · have t : y=e.low := by simpa [other,h] using eq.symm
      exact o.1 (t ▸ yq)

end BHPT.SmallCore.Assisted
