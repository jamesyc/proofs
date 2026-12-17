module
public import BHPT.NibbleUniformMatching
public import BHPT.BinaryResources

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat}

def oldSite (m B : Nat) (x : Fin v) : Fin (v+m*B) := x.castAdd (m*B)

def freshSite (v : Nat) (e : Fin m) (j : Fin B) : Fin (v+m*B) :=
  Fin.natAdd v (pairCode e j)

theorem oldSite_inj {m B : Nat} {x y : Fin v} (h : oldSite m B x=oldSite m B y) : x=y :=
  Fin.ext (congrArg (fun i : Fin (v+m*B) => i.val) h)

theorem freshSite_inj {B : Nat} {e f : Fin m} {i j : Fin B} (h : freshSite v e i=freshSite v f j) :
    e=f ∧ i=j := by
  have val := congrArg Fin.val h
  change v+(pairCode e i).val=v+(pairCode f j).val at val
  exact pairCode_inj (Fin.ext (by omega))

theorem old_fresh_ne {B : Nat} (x : Fin v) (e : Fin m) (i : Fin B) :
    oldSite m B x≠freshSite v e i := by
  intro h
  have val := congrArg Fin.val h
  have safe := x.isLt
  change x.val=v+(pairCode e i).val at val
  omega

def privateSite (v B : Nat) (e : Fin m) (r : Nat) (j : Fin (B-r)) : Fin (v+m*B) :=
  freshSite v e ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.sub_le ..)⟩

def padSupport (G : Hypergraph v m) (B : Nat) (e : Fin m) : List (Fin (v+m*B)) :=
  (G.support e).map (oldSite m B) ++
    (List.finRange (B-(G.support e).length)).map (privateSite v B e (G.support e).length)

theorem old_site_exact (G : Hypergraph v m) (B : Nat) (x : Fin v) (e : Fin m) :
    oldSite m B x∈padSupport G B e ↔ x∈G.support e := by
  constructor
  · intro h
    rcases List.mem_append.mp h with u|w
    · obtain ⟨y,hy,eq⟩ := List.mem_map.mp u
      exact (oldSite_inj eq) ▸ hy
    · obtain ⟨j,_,eq⟩ := List.mem_map.mp w
      exact False.elim (old_fresh_ne x e _ eq.symm)
  · intro h
    exact List.mem_append_left _ (List.mem_map.mpr ⟨x,h,rfl⟩)

theorem support_private_owner (G : Hypergraph v m) (B : Nat) {x : Fin (v+m*B)}
    (fresh : v≤x.val) {e f : Fin m} (he : x∈padSupport G B e) (hf : x∈padSupport G B f) :
    e=f := by
  have priv (u : Fin m) (hx : x∈padSupport G B u) : ∃ j : Fin B,x=freshSite v u j := by
    rcases List.mem_append.mp hx with a|a
    · obtain ⟨y,_,eq⟩ := List.mem_map.mp a
      have hx := congrArg Fin.val eq
      change y.val=x.val at hx
      exact False.elim (by have q := y.isLt; omega)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp a
      exact ⟨_,rfl⟩
  obtain ⟨e',he'⟩ := priv e he
  obtain ⟨f',hf'⟩ := priv f hf
  exact (freshSite_inj (he'.symm.trans hf')).1

def padRank (G : Hypergraph v m) (B : Nat) : Hypergraph (v+m*B) m where
  support := padSupport G B
  present := by
    intro e h
    have h' := congrArg List.length h
    simp only [padSupport,List.length_append,List.length_map,List.length_finRange,List.length_nil] at h'
    have q : 0<(G.support e).length := List.length_pos_iff.mpr (G.present e)
    omega
  vertexNodup := by
    intro e
    apply List.pairwise_append.mpr
    refine ⟨nodup_key_of_injective_on _ _ (G.vertexNodup e) (fun _ _ h => oldSite_inj h),
      nodup_key_of_injective_on _ _ (List.nodup_finRange _) (fun _ _ h => ?_),?_⟩
    · exact Fin.ext (congrArg (fun j : Fin B => j.val) (freshSite_inj h).2)
    · intro x hx y hy eq
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact old_fresh_ne z e _ eq

theorem pad_rank_exact (G : Hypergraph v m) (B : Nat) (cap : ∀ e,(G.support e).length≤B) (e : Fin m) :
    ((padRank G B).support e).length=B := by
  have h := cap e
  simp only [padRank,padSupport,List.length_append,List.length_map,List.length_finRange]
  omega

theorem support_pad_original_iff (G : Hypergraph v m) (B : Nat) (e : Fin m) (x : Fin v) :
    oldSite m B x∈(padRank G B).support e ↔ x∈G.support e :=
  old_site_exact G B x e

/-- Private padding sites never appear in the public matching semantics.
Projecting a returned state preserves exactly its selected edges. -/
def projectPad (G : Hypergraph v m) (B : Nat) (S : State (padRank G B)) : State G where
  matching := S.matching
  active := S.active ∘ oldSite m B
  disjoint := S.disjoint.imp (fun h x hx hy =>
    h (oldSite m B x) ((old_site_exact G B ..).mpr hx) ((old_site_exact G B ..).mpr hy))
  unused := fun e he x hx => S.unused e he (oldSite m B x) ((old_site_exact G B ..).mpr hx)

def liftFactor (B : Nat) (f : Factor v m) : Factor (v+m*B) m :=
  ⟨oldSite m B f.site,f.base,f.ref,f.value⟩

def liftTest (B : Nat) (T : ProductTest v m) : ProductTest (v+m*B) m :=
  T.map (fun t => t.map (liftFactor B))

theorem lift_factor_value (G : Hypergraph v m) (B : Nat) (S : State (padRank G B)) (f : Factor v m) :
    S.valueAt (liftFactor B f)=(projectPad G B S).valueAt f := by
  unfold State.valueAt
  have h : (fun e => decide ((liftFactor B f).site∈(padRank G B).support e))=
      (fun e => decide (f.site∈G.support e)) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [liftFactor,decide_eq_true_eq,support_pad_original_iff]
  rw [h]
  rfl

theorem lift_test_actual (G : Hypergraph v m) (B : Nat) (S : State (padRank G B)) (T : ProductTest v m) :
    actualTest S (liftTest B T)=actualTest (projectPad G B S) T := by
  unfold actualTest liftTest
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change actualProduct S (t.map (liftFactor B))=actualProduct (projectPad G B S) t
  unfold actualProduct
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro f _
  exact lift_factor_value G B S f

theorem lift_test_reference (B : Nat) (T : ProductTest v m) : referenceTest (liftTest B T)=referenceTest T := by
  unfold referenceTest liftTest
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  change referenceProduct (t.map (liftFactor B))=referenceProduct t
  unfold referenceProduct
  rw [List.map_map]
  rfl

end BHPT.Nibble
