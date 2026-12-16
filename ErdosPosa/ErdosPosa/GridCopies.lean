module
public import ErdosPosa.Grid

@[expose] public section
namespace ErdosPosa

def Model.ofEmbedding {X Y : Type} {H : Graph X} {G : Graph Y}
    (f : X → Y) (hinj : ∀ {x y}, f x = f y → x = y)
    (hmap : ∀ {x y}, H.adj x y → G.adj (f x) (f y)) : Model H G where
  branch x y := y = f x
  inhabit x := ⟨f x,rfl⟩
  disjoint := fun ha hb => hinj (ha.symm.trans hb)
  connected := by
    intro i u v hu hv
    change u = f i at hu
    change v = f i at hv
    subst u
    subst v
    exact .refl rfl
  edges := fun h => ⟨_,_,rfl,rfl,hmap h⟩

def copyGridEmbedding {s q : Nat} (x : Fin q × (Fin s × Fin s)) :
    Fin (s*q) × Fin (s*q) := by
  have hprod := Nat.mul_le_mul_left s (Nat.succ_le_of_lt x.1.isLt)
  have h := x.2.1.isLt
  have hy := x.2.2.isLt
  rw [Nat.mul_succ] at hprod
  exact ⟨⟨s*x.1.val + x.2.1.val, by omega⟩, ⟨x.2.2.val, by omega⟩⟩

theorem copyGridEmbedding_inj {s q : Nat} {u v : Fin q × (Fin s × Fin s)}
    (he : copyGridEmbedding u = copyGridEmbedding v) : u = v := by
  have hr : s*u.1.val+u.2.1.val = s*v.1.val+v.2.1.val :=
    congrArg (fun a => a.1.val) he
  have hc : u.2.2.val = v.2.2.val := congrArg (fun a => a.2.val) he
  have hs : 0 < s := Nat.zero_lt_of_lt u.2.1.isLt
  have hi := congrArg (fun x => x/s) hr
  rw [Nat.mul_add_div hs,Nat.mul_add_div hs,Nat.div_eq_of_lt u.2.1.isLt,
    Nat.div_eq_of_lt v.2.1.isLt,Nat.add_zero,Nat.add_zero] at hi
  have hx := congrArg (fun x => x%s) hr
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt u.2.1.isLt,
    Nat.mod_eq_of_lt v.2.1.isLt] at hx
  exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hx) (Fin.ext hc))

theorem copyGridEmbedding_adj {s q : Nat} {u v : Fin q × (Fin s × Fin s)}
    (h : (copyGraph (grid s) q).adj u v) :
    (grid (s*q)).adj (copyGridEmbedding u) (copyGridEmbedding v) := by
  have hp : u.1 = v.1 := h.1
  have hrow : s*u.1.val = s*v.1.val := congrArg (fun i : Fin q => s*i.val) hp
  have ha := h.2
  change (u.2.1=v.2.1 ∧ (u.2.2.val+1=v.2.2.val ∨ v.2.2.val+1=u.2.2.val)) ∨
    (u.2.2=v.2.2 ∧ (u.2.1.val+1=v.2.1.val ∨ v.2.1.val+1=u.2.1.val)) at ha
  rcases ha with ⟨he,hs⟩ | ⟨he,hs⟩
  · exact Or.inl ⟨Fin.ext (by
      change s*u.1.val+u.2.1.val = s*v.1.val+v.2.1.val
      rw [hrow,he]),hs⟩
  · refine Or.inr ⟨Fin.ext (congrArg (fun x : Fin s => x.val) he),?_⟩
    change (s*u.1.val+u.2.1.val+1=s*v.1.val+v.2.1.val) ∨
      (s*v.1.val+v.2.1.val+1=s*u.1.val+u.2.1.val)
    omega

def copies_in_grid (s q : Nat) : Model (copyGraph (grid s) q) (grid (s*q)) :=
  Model.ofEmbedding copyGridEmbedding copyGridEmbedding_inj copyGridEmbedding_adj

def TreeDecomposition.widen {V : Type} {G : Graph V} {S : Region V} {a b : Nat}
    (tw : TreeDecomposition G S a) (hle : a ≤ b) : TreeDecomposition G S b where
  order := tw.order
  tree := tw.tree
  connected := tw.connected
  acyclic := tw.acyclic
  bag := tw.bag
  bound := fun i => Nat.le_trans (tw.bound i) hle
  covers := tw.covers
  edge_covered := tw.edge_covered
  trace := tw.trace

end ErdosPosa
