module
public import BHPT.AtomDecompYlens
public import BHPT.PinUniformStock

@[expose] public section

namespace BHPT.AtomPrep.PinSample
open Coins Nibble TerminalMoments AtomDecomposition
variable {α β : Type} [DecidableEq α]

/-- One fixed physical copy can occur at only one rank in an
ordered injection. Any nonlinear function of its weighted
contribution therefore has the exact one-hit mixture law. -/
theorem one_hit_function (n : Nat) (x : α) (w : Fin n→Rat) (f : Rat→Rat)
    (L : List α) (nd : L.Nodup) :
    f (((List.finRange n).map fun j=>if L[j.val]?=some x then w j else 0).sum)=
      f 0+((List.finRange n).map fun j=>(f (w j)-f 0)*atSlot x j.val L).sum := by
  by_cases haveHit : ∃ j : Fin n,L[j.val]?=some x
  · obtain ⟨j,m⟩ := haveHit
    have unique (k : Fin n) (t : L[k.val]?=some x) : k=j := by
      have kj : k.val<L.length := (List.getElem?_eq_some_iff.mp t).choose
      have jj : j.val<L.length := (List.getElem?_eq_some_iff.mp m).choose
      have eq : L[k.val]=L[j.val] := (List.getElem?_eq_some_iff.mp t).choose_spec.trans
        (List.getElem?_eq_some_iff.mp m).choose_spec.symm
      exact Fin.ext (nd.getElem_inj.mp eq)
    have r : ((List.finRange n).map (fun k=>if L[k.val]?=some x then w k else 0)).sum=w j := by
      have eq (k : Fin n) : (if L[k.val]?=some x then w k else 0)=(if k=j then w k else 0) := by
        by_cases e : k=j
        · subst k; simp [m]
        · have no : L[k.val]?≠some x := fun h=>e (unique k h)
          simp [e,no]
      rw [funext eq]
      exact Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange j) w
    have s : ((List.finRange n).map (fun k=>(f (w k)-f 0)*atSlot x k.val L)).sum=f (w j)-f 0 := by
      have eq (k : Fin n) : (f (w k)-f 0)*atSlot x k.val L=(if k=j then f (w k)-f 0 else 0) := by
        by_cases e : k=j
        · subst k; simp [atSlot,indicator,m,Rat.mul_one]
        · have no : L[k.val]?≠some x := fun h=>e (unique k h)
          simp [atSlot,indicator,e,no,Rat.mul_zero]
      rw [funext eq]
      exact Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange j) (fun k=>f (w k)-f 0)
    rw [r,s]
    grind
  · have none (j : Fin n) : L[j.val]?≠some x := fun e=>haveHit ⟨j,e⟩
    simp only [none,ite_false,rat_sum_const,Rat.mul_zero,atSlot,indicator,decide_false,
      Bool.false_eq_true,Rat.add_zero]

theorem one_hit_pushforward (A : List α) (n : Nat) (nd : A.Nodup) (fit : n≤A.length)
    (x : α) (hx : x∈A) (w : Fin n→Rat) (f : Rat→Rat) :
    takeMean A n (fun L=>f (((List.finRange n).map fun j=>if L[j.val]?=some x then w j else 0).sum))=
      f 0+(A.length:Rat)⁻¹*((List.finRange n).map fun j=>f (w j)-f 0).sum := by
  rw [uniform_agreement A n nd fit
    (g:=fun L=>f 0+((List.finRange n).map fun j=>(f (w j)-f 0)*atSlot x j.val L).sum)
    (fun L _ no _=>one_hit_function n x w f L no),
    uniform_add,uniform_const,uniform_sum]
  have u (j : Fin n) : takeMean A n (fun L=>(f (w j)-f 0)*atSlot x j.val L)=
      (A.length:Rat)⁻¹*(f (w j)-f 0) := by
    rw [uniform_scale,slot_uniform A n j.val nd fit j.isLt hx,Rat.mul_comm]
  rw [funext u,rat_sum_map_scale]

end BHPT.AtomPrep.PinSample
