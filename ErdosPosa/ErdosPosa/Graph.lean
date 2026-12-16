module
public import ErdosPosa.Statement

@[expose] public section
namespace ErdosPosa

theorem Reach.preserve {V : Type} {G : Graph V} {B U : Region V} {x y : V}
    (p : Reach G B x y) (hx : U x)
    (h : ∀ {u v}, U u → B v → G.adj u v → U v) : U y := by
  induction p with
  | refl => exact hx
  | step _ he hv ih => exact h ih hv he

theorem Model.propagate {V P : Type} {H : Graph P} {G : Graph V}
    (M : Model H G) (hc : Connected H) {U : Region V}
    (hclosed : ∀ {u v}, U u → M.support v → G.adj u v → U v)
    {x : V} (hx : M.support x) (hxu : U x) : M.In U := by
  intro y hy
  obtain ⟨i, hxi⟩ := hx
  obtain ⟨j, hyj⟩ := hy
  have hi : ∀ z, M.branch i z → U z := fun z hz =>
    (M.connected i x z hxi hz).preserve hxu (fun hu hv he => hclosed hu ⟨i, hv⟩ he)
  have hstep : ∀ {a b}, (∀ z, M.branch a z → U z) →
      allVertices b → H.adj a b → ∀ z, M.branch b z → U z := by
    intro a b ha _ hab z hz
    obtain ⟨u,v,hu,hv,he⟩ := M.edges hab
    exact (M.connected b v z hv hz).preserve (hclosed (ha u hu) ⟨b,hv⟩ he)
      (fun hp hq hpq => hclosed hp ⟨b,hq⟩ hpq)
  exact ((hc i j).preserve (U := fun a => ∀ z, M.branch a z → U z) hi hstep) y hyj

def copyGraph {P : Type} (H : Graph P) (q : Nat) : Graph (Fin q × P) where
  adj u v := u.1 = v.1 ∧ H.adj u.2 v.2
  symm := fun ⟨he, ha⟩ => ⟨he.symm, H.symm ha⟩
  loopless := fun u ha => H.loopless u.2 ha.2

def Packing.toCopyModel {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {q : Nat} (K : Packing H G R q) : Model (copyGraph H q) G where
  branch ij := (K.model ij.1).branch ij.2
  inhabit ij := (K.model ij.1).inhabit ij.2
  disjoint := by
    rintro ⟨i,a⟩ ⟨j,b⟩ v ha hb
    have hij : i = j := K.disjoint ⟨a,ha⟩ ⟨b,hb⟩
    subst j
    have hab : a = b := (K.model i).disjoint ha hb
    subst b
    rfl
  connected ij := (K.model ij.1).connected ij.2
  edges := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ⟨hij,hab⟩
    change i = j at hij
    subst j
    exact (K.model i).edges hab

theorem Packing.hasCopyModel {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {q : Nat} (K : Packing H G R q) :
    HasModel (copyGraph H q) G R := by
  refine ⟨K.toCopyModel, ?_⟩
  rintro v ⟨⟨i,j⟩, hj⟩
  exact K.within i ⟨j,hj⟩

def Model.toCopyPacking {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {q : Nat} {M : Model (copyGraph H q) G} (h : M.In R) :
    Packing H G R q where
  model i :=
    { branch := fun j => M.branch (i,j)
      inhabit := fun j => M.inhabit (i,j)
      disjoint := fun ha hb => congrArg Prod.snd (M.disjoint ha hb)
      connected := fun j => M.connected (i,j)
      edges := fun hab => M.edges ⟨rfl,hab⟩ }
  within := by
    rintro i v ⟨j,hj⟩
    exact h ⟨(i,j),hj⟩
  disjoint := by
    rintro i j v ⟨a,ha⟩ ⟨b,hb⟩
    exact congrArg Prod.fst (M.disjoint ha hb)

theorem copyPacking_iff {V P : Type} {H : Graph P} {G : Graph V}
    {R : Region V} {q : Nat} :
    Nonempty (Packing H G R q) ↔ HasModel (copyGraph H q) G R := by
  constructor
  · exact fun ⟨K⟩ => K.hasCopyModel
  · exact fun ⟨_,h⟩ => ⟨Model.toCopyPacking h⟩

theorem Reach.trans {V : Type} {G : Graph V} {R : Region V} {x y z : V}
    (a : Reach G R x y) (b : Reach G R y z) : Reach G R x z := by
  induction b with
  | refl => exact a
  | step _ he hw ih => exact ih.step he hw

theorem Reach.mono {V : Type} {G : Graph V} {R S : Region V} {x y : V}
    (a : Reach G R x y) (h : ∀ ⦃v⦄, R v → S v) : Reach G S x y := by
  induction a with
  | refl hv => exact .refl (h hv)
  | step _ he hv ih => exact ih.step he (h hv)

theorem Model.liftReach {V Q : Type} {G : Graph V} {J : Graph Q}
    (M : Model J G) {B : Region Q} {i j : Q} (p : Reach J B i j)
    {u v : V} (hu : M.branch i u) (hv : M.branch j v) :
    Reach G (fun x => ∃ q, B q ∧ M.branch q x) u v := by
  induction p generalizing v with
  | refl hi =>
    exact (M.connected i u v hu hv).mono (fun {_} hw => ⟨i,hi,hw⟩)
  | @step j k prev hjk hk ih =>
    obtain ⟨x,y,hx,hy,he⟩ := M.edges hjk
    exact ((ih hx).step he ⟨k,hk,hy⟩).trans
      ((M.connected k y v hy hv).mono (fun {_} hw => ⟨k,hk,hw⟩))

def Model.compose {V Q P : Type} {G : Graph V} {J : Graph Q} {H : Graph P}
    (A : Model H J) (M : Model J G) : Model H G where
  branch i x := ∃ q, A.branch i q ∧ M.branch q x
  inhabit := by
    intro i
    obtain ⟨q,hq⟩ := A.inhabit i
    obtain ⟨x,hx⟩ := M.inhabit q
    exact ⟨x,q,hq,hx⟩
  disjoint := by
    rintro i j v ⟨q,hq,hv⟩ ⟨r,hr,hw⟩
    have hqr := M.disjoint hv hw
    subst r
    exact A.disjoint hq hr
  connected := by
    rintro i u v ⟨x,hx,hu⟩ ⟨y,hy,hv⟩
    exact M.liftReach (A.connected i x y hx hy) hu hv
  edges := by
    intro i j hij
    obtain ⟨x,y,hx,hy,he⟩ := A.edges hij
    obtain ⟨u,v,hu,hv,huv⟩ := M.edges he
    exact ⟨u,v,⟨x,hx,hu⟩,⟨y,hy,hv⟩,huv⟩

theorem Model.compose_subset {V Q P : Type} {G : Graph V} {J : Graph Q} {H : Graph P}
    (A : Model H J) (M : Model J G) : (A.compose M).In M.support := by
  rintro v ⟨i,q,_,hv⟩
  exact ⟨q,hv⟩

def Packing.compose {V Q P : Type} {G : Graph V} {J : Graph Q} {H : Graph P}
    {R : Region V} {k : Nat} (A : Model H J) (B : Packing J G R k) :
    Packing H G R k where
  model i := A.compose (B.model i)
  within i := fun {_} hv => B.within i (A.compose_subset (B.model i) hv)
  disjoint := fun ha hb => B.disjoint (A.compose_subset _ ha) (A.compose_subset _ hb)

theorem Reach.source {V : Type} {G : Graph V} {R : Region V} {x y : V}
    (p : Reach G R x y) : R x := by
  induction p with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem Reach.target {V : Type} {G : Graph V} {R : Region V} {x y : V}
    (p : Reach G R x y) : R y := by
  cases p with
  | refl hx => exact hx
  | step _ _ hy => exact hy

theorem Reach.reverse {V : Type} {G : Graph V} {R : Region V} {x y : V}
    (p : Reach G R x y) : Reach G R y x := by
  induction p with
  | refl hx => exact .refl hx
  | step a he hz ih =>
    exact ((Reach.refl hz).step (G.symm he) a.target).trans ih

end ErdosPosa
