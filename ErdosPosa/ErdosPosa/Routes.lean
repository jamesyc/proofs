module
public import ErdosPosa.Graph
public import ErdosPosa.Density
public import ErdosPosa.Counting

@[expose] public section
namespace ErdosPosa

/-- A finite walk, retaining the list of vertices after its starting vertex. -/
inductive RouteWalk {V : Type} (G : Graph V) : V → V → Type
  | nil (u : V) : RouteWalk G u u
  | cons {u v z : V} (edge : G.adj u v) (rest : RouteWalk G v z) : RouteWalk G u z

def RouteWalk.tailVertices {V : Type} {G : Graph V} {u v : V}
    (w : RouteWalk G u v) : List V :=
  match w with
  | .nil _ => []
  | .cons (v := x) _ rest => x :: rest.tailVertices

def RouteWalk.length {V : Type} {G : Graph V} {u v : V}
    (w : RouteWalk G u v) : Nat := w.tailVertices.length

theorem RouteWalk.end_mem {V : Type} {G : Graph V} {u v : V}
    (w : RouteWalk G u v) : v = u ∨ v ∈ w.tailVertices := by
  induction w with
  | nil _ => exact Or.inl rfl
  | cons he rest ih =>
    rcases ih with h | h
    · exact Or.inr (List.mem_cons.mpr (Or.inl h))
    · exact Or.inr (List.mem_cons.mpr (Or.inr h))

theorem RouteWalk.reach_prefix {V : Type} {G : Graph V} {B : Region V}
    {u v x : V} (w : RouteWalk G u v) (hu : B u)
    (hw : ∀ {y}, y ∈ w.tailVertices → B y) (hx : x = u ∨ x ∈ w.tailVertices) :
    Reach G B u x := by
  induction w with
  | nil a =>
    have he : x = a := by simpa [tailVertices] using hx
    subst x
    exact .refl hu
  | @cons a b z he rest ih =>
    rcases hx with h | h
    · subst x
      exact .refl hu
    · have hb : B b := hw (by simp [tailVertices])
      have hr : ∀ {y}, y ∈ rest.tailVertices → B y :=
        fun {_} hy => hw (List.mem_cons.mpr (Or.inr hy))
      exact ((Reach.refl hu).step he hb).trans (ih hb (fun {_} hy => hr hy) (List.mem_cons.mp h))

theorem RouteWalk.reach {V : Type} {G : Graph V} {B : Region V} {u v : V}
    (w : RouteWalk G u v) (hu : B u) (hw : ∀ {y}, y ∈ w.tailVertices → B y) :
    Reach G B u v :=
  w.reach_prefix hu (fun {_} hy => hw hy) w.end_mem

/--
Data from selected clusters and pairwise disjoint, trimmed routes in §2.
A route goes from `left` in its source cluster along `middle`, then takes
the single edge `lastEdge` into `right` in its target cluster. Therefore
the vertices after the start of `middle` are exactly the route interiors.
The spokes stay inside their respective clusters.
-/
structure CliqueRoutes {V I : Type} (G : Graph V) (E : Type) where
  cluster : I → Region V
  center : I → V
  center_mem : ∀ i, cluster i (center i)
  clusters_disjoint : ∀ {i j x}, cluster i x → cluster j x → i = j
  source : E → I
  target : E → I
  left : E → V
  right : E → V
  beforeRight : E → V
  leftSpoke : ∀ e, RouteWalk G (center (source e)) (left e)
  rightSpoke : ∀ e, RouteWalk G (center (target e)) (right e)
  leftSpoke_inside : ∀ {e x}, x ∈ (leftSpoke e).tailVertices → cluster (source e) x
  rightSpoke_inside : ∀ {e x}, x ∈ (rightSpoke e).tailVertices → cluster (target e) x
  middle : ∀ e, RouteWalk G (left e) (beforeRight e)
  lastEdge : ∀ e, G.adj (beforeRight e) (right e)
  middle_avoids : ∀ {e i x}, x ∈ (middle e).tailVertices → ¬cluster i x
  middles_disjoint : ∀ {e f x}, x ∈ (middle e).tailVertices →
    x ∈ (middle f).tailVertices → e = f
  covers : ∀ {i j}, i ≠ j →
    ∃ e, (source e = i ∧ target e = j) ∨ (source e = j ∧ target e = i)

def completeGraph (I : Type) : Graph I where
  adj i j := i ≠ j
  symm := fun h h' => h h'.symm
  loopless := fun _ h => h rfl

namespace CliqueRoutes

variable {V I E : Type} {G : Graph V} (R : CliqueRoutes (I := I) G E)

def hub (i : I) (x : V) : Prop :=
  x = R.center i ∨
  (∃ e, R.source e = i ∧ x ∈ (R.leftSpoke e).tailVertices) ∨
  (∃ e, R.target e = i ∧ x ∈ (R.rightSpoke e).tailVertices)

def branch (i : I) (x : V) : Prop :=
  R.hub i x ∨ ∃ e, R.source e = i ∧ x ∈ (R.middle e).tailVertices

theorem hub_inside {i : I} {x : V} (h : R.hub i x) : R.cluster i x := by
  rcases h with h | ⟨e,h,hx⟩ | ⟨e,h,hx⟩
  · simpa only [h] using R.center_mem i
  · simpa only [h] using R.leftSpoke_inside hx
  · simpa only [h] using R.rightSpoke_inside hx

theorem left_hub (e : E) : R.hub (R.source e) (R.left e) := by
  rcases (R.leftSpoke e).end_mem with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e,rfl,h⟩)

theorem right_hub (e : E) : R.hub (R.target e) (R.right e) := by
  rcases (R.rightSpoke e).end_mem with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨e,rfl,h⟩)

theorem fromCenter_hub {i : I} {x : V} (h : R.hub i x) :
    Reach G (R.branch i) (R.center i) x := by
  rcases h with hx | ⟨e,he,hx⟩ | ⟨e,he,hx⟩
  · subst x
    exact .refl (Or.inl (Or.inl rfl))
  · subst i
    exact (R.leftSpoke e).reach_prefix (Or.inl (Or.inl rfl))
      (fun {_} hm => Or.inl (Or.inr (Or.inl ⟨e,rfl,hm⟩))) (Or.inr hx)
  · subst i
    exact (R.rightSpoke e).reach_prefix (Or.inl (Or.inl rfl))
      (fun {_} hm => Or.inl (Or.inr (Or.inr ⟨e,rfl,hm⟩))) (Or.inr hx)

theorem fromCenter {i : I} {x : V} (h : R.branch i x) :
    Reach G (R.branch i) (R.center i) x := by
  rcases h with h | ⟨e,he,hx⟩
  · exact R.fromCenter_hub h
  · subst i
    exact (R.fromCenter_hub (R.left_hub e)).trans
      ((R.middle e).reach_prefix (Or.inl (R.left_hub e))
        (fun {_} hm => Or.inr ⟨e,rfl,hm⟩) (Or.inr hx))

theorem branches_disjoint {i j : I} {x : V}
    (h : R.branch i x) (h' : R.branch j x) : i = j := by
  rcases h with h | ⟨e,he,hx⟩ <;> rcases h' with h' | ⟨f,hf,hx'⟩
  · exact R.clusters_disjoint (R.hub_inside h) (R.hub_inside h')
  · exact (R.middle_avoids hx' (R.hub_inside h)).elim
  · exact (R.middle_avoids hx (R.hub_inside h')).elim
  · have h := R.middles_disjoint hx hx'
    subst f
    exact he.symm.trans hf

theorem beforeRight_branch (e : E) : R.branch (R.source e) (R.beforeRight e) := by
  rcases (R.middle e).end_mem with h | h
  · rw [h]
    exact Or.inl (R.left_hub e)
  · exact Or.inr ⟨e,rfl,h⟩

/-- Assign each trimmed route interior to its source cluster. -/
def model : Model (completeGraph I) G where
  branch := R.branch
  inhabit i := ⟨R.center i, Or.inl (Or.inl rfl)⟩
  disjoint h h' := R.branches_disjoint h h'
  connected _ _ _ h h' := (R.fromCenter h).reverse.trans (R.fromCenter h')
  edges := by
    intro i j h
    obtain ⟨e, hh⟩ := R.covers h
    have hleft := R.beforeRight_branch e
    have hright : R.branch (R.target e) (R.right e) := Or.inl (R.right_hub e)
    rcases hh with ⟨hi,hj⟩ | ⟨hj,hi⟩
    · exact ⟨R.beforeRight e,R.right e,hi ▸ hleft,hj ▸ hright,R.lastEdge e⟩
    · exact ⟨R.right e,R.beforeRight e,hi ▸ hright,hj ▸ hleft,G.symm (R.lastEdge e)⟩

def paidVertices (e : E) : List V :=
  (R.leftSpoke e).tailVertices ++ (R.rightSpoke e).tailVertices ++ (R.middle e).tailVertices

theorem paidVertices_length (e : E) :
    (R.paidVertices e).length =
      (R.leftSpoke e).length + (R.rightSpoke e).length + (R.middle e).length := by
  simp [paidVertices, RouteWalk.length, Nat.add_assoc]

private theorem flatMap_length_bounded {A B : Type} (l : List A) (f : A → List B)
    {bound : Nat} (h : ∀ a ∈ l, (f a).length ≤ bound) : (l.flatMap f).length ≤ l.length * bound := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
      |> (by simpa [Nat.add_comm] using ·)

/-- The selected model is supported on its centers, bounded spokes and
bounded trimmed routes, not on the entire clusters. -/
theorem model_support_bounded (is : List I) (es : List E)
    (his : ∀ i, i ∈ is) (hes : ∀ e, e ∈ es) {r q : Nat}
    (hl : ∀ e, (R.leftSpoke e).length ≤ r)
    (hr : ∀ e, (R.rightSpoke e).length ≤ r)
    (hm : ∀ e, (R.middle e).length ≤ q) :
    ∃ vs : List V, vs.length ≤ is.length + es.length * (2*r+q) ∧
      R.model.In (fun v => v ∈ vs) := by
  refine ⟨is.map R.center ++ es.flatMap R.paidVertices, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    apply Nat.add_le_add_left
    apply flatMap_length_bounded
    intro e _
    rw [R.paidVertices_length]
    have h1 := hl e
    have h2 := hr e
    have h3 := hm e
    omega
  · rintro x ⟨i,h⟩
    change R.branch i x at h
    rcases h with (h | ⟨e,_,hm⟩ | ⟨e,_,hm⟩) | ⟨e,_,hm⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,his i,h.symm⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨e,hes e,List.mem_append_left _ (List.mem_append_left _ hm)⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨e,hes e,List.mem_append_left _ (List.mem_append_right _ hm)⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨e,hes e,List.mem_append_right _ hm⟩)

end CliqueRoutes

namespace RouteWalk

variable {V : Type} {G : Graph V} {u v : V}

/-- Visit a target region for the first time. The retained walk stops one
edge before entering it, so all retained vertices avoid the target. -/
theorem firstHit (w : RouteWalk G u v) (B : Region V) (hu : ¬B u) (hv : B v) :
    ∃ y z, ∃ p : RouteWalk G u y, G.adj y z ∧ B z ∧ z ∈ w.tailVertices ∧
      (∀ {x}, x ∈ p.tailVertices → x ∈ w.tailVertices ∧ ¬B x) ∧ p.length + 1 ≤ w.length := by
  classical
  induction w with
  | nil a => exact (hu hv).elim
  | @cons a b z he rest ih =>
    by_cases hb : B b
    · refine ⟨a,b,.nil a,he,hb,by simp [tailVertices],?_,?_⟩
      · intro x hx
        simp [tailVertices] at hx
      · simp [length, tailVertices]
    · obtain ⟨y,z,p,hyz,hz,hzm,hp,hpn⟩ := ih hb hv
      refine ⟨y,z,.cons he p,hyz,hz,List.mem_cons.mpr (Or.inr hzm),?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · subst x
          exact ⟨by simp [tailVertices],hb⟩
        · obtain ⟨hx',hxB⟩ := hp hx
          exact ⟨List.mem_cons.mpr (Or.inr hx'),hxB⟩
      · simp only [length, tailVertices, List.length_cons] at *
        omega

/-- Start at the last visit to a region and retain the remaining walk. -/
theorem lastDeparture (w : RouteWalk G u v) (A : Region V)
    (hex : ∃ x, (x = u ∨ x ∈ w.tailVertices) ∧ A x) :
    ∃ a, ∃ p : RouteWalk G a v, A a ∧ (a = u ∨ a ∈ w.tailVertices) ∧
      (∀ {x}, x ∈ p.tailVertices → x ∈ w.tailVertices ∧ ¬A x) ∧ p.length ≤ w.length := by
  classical
  induction w with
  | nil a =>
    obtain ⟨x,hxa,hx⟩ := hex
    have he : x = a := by simpa [tailVertices] using hxa
    subst x
    exact ⟨a,.nil a,hx,Or.inl rfl,fun {_} h => ⟨h,by simp [tailVertices] at h⟩,Nat.le_refl _⟩
  | @cons a b z he rest ih =>
    by_cases hb : ∃ x, (x = b ∨ x ∈ rest.tailVertices) ∧ A x
    · obtain ⟨a',p,ha',ha'm,hp,hpn⟩ := ih hb
      refine ⟨a',p,ha',Or.inr (List.mem_cons.mpr ha'm),?_,?_⟩
      · intro x hx
        obtain ⟨hx',hxA⟩ := hp hx
        exact ⟨List.mem_cons.mpr (Or.inr hx'),hxA⟩
      · simp only [length, tailVertices, List.length_cons] at *
        omega
    · obtain ⟨x,hx,hxA⟩ := hex
      have ha : A a := by
        rcases hx with h | h
        · rwa [← h]
        · exact (hb ⟨x,List.mem_cons.mp h,hxA⟩).elim
      refine ⟨a,.cons he rest,ha,Or.inl rfl,?_,Nat.le_refl _⟩
      intro x hx
      exact ⟨hx,fun hx' => hb ⟨x,List.mem_cons.mp hx,hx'⟩⟩

end RouteWalk

/-- A walk trimmed at its first target visit and at its last source visit
before that. The interiors are all still vertices of the original walk. -/
structure TrimmedRoute {V : Type} {G : Graph V} {u v : V}
    (w : RouteWalk G u v) (A B : Region V) where
  left : V
  right : V
  beforeRight : V
  middle : RouteWalk G left beforeRight
  lastEdge : G.adj beforeRight right
  left_source : A left
  right_target : B right
  left_mem : left = u ∨ left ∈ w.tailVertices
  right_mem : right ∈ w.tailVertices
  middle_mem : ∀ {x}, x ∈ middle.tailVertices → x ∈ w.tailVertices
  avoids_source : ∀ {x}, x ∈ middle.tailVertices → ¬A x
  avoids_target : ∀ {x}, x ∈ middle.tailVertices → ¬B x
  short : middle.length + 1 ≤ w.length

theorem RouteWalk.trim {V : Type} {G : Graph V} {u v : V}
    (w : RouteWalk G u v) {A B : Region V} (ha : A u) (hb : B v) (hab : ¬B u) :
    Nonempty (TrimmedRoute w A B) := by
  obtain ⟨y,z,p,hyz,hz,hzw,hp,hpn⟩ := w.firstHit B hab hb
  obtain ⟨a,q,ha',hap,hq,hqn⟩ := p.lastDeparture A ⟨u,Or.inl rfl,ha⟩
  refine ⟨{
    left := a
    right := z
    beforeRight := y
    middle := q
    lastEdge := hyz
    left_source := ha'
    right_target := hz
    left_mem := hap.imp_right (fun h => (hp h).1)
    right_mem := hzw
    middle_mem := fun h => (hp (hq h).1).1
    avoids_source := fun h => (hq h).2
    avoids_target := fun h => (hp (hq h).1).2
    short := by omega }⟩

/-- The lists used to encode walks; unlike `tailVertices` this includes the start. -/
def RouteWalk.vertices {V : Type} {G : Graph V} {u v : V}
    (w : RouteWalk G u v) : List V := u :: w.tailVertices

def RouteWalk.Within {V : Type} {G : Graph V} {u v : V}
    (w : RouteWalk G u v) (B : Region V) : Prop := ∀ x ∈ w.vertices, B x

/-- The selected clusters and original pair routes before trimming.
The condition `no_third_cluster` records the absence of a bad triple
among the selected clusters. -/
structure SelectedRoutes {V I : Type} (G : Graph V) (E : Type) (radius budget : Nat) where
  cluster : I → Region V
  center : I → V
  center_mem : ∀ i, cluster i (center i)
  clusters_disjoint : ∀ {i j x}, cluster i x → cluster j x → i = j
  spoke : ∀ i x, cluster i x → ∃ w : RouteWalk G (center i) x,
    w.length ≤ radius ∧ w.Within (cluster i)
  source : E → I
  target : E → I
  distinct : ∀ e, source e ≠ target e
  left : E → V
  right : E → V
  walk : ∀ e, RouteWalk G (left e) (right e)
  left_mem : ∀ e, cluster (source e) (left e)
  right_mem : ∀ e, cluster (target e) (right e)
  walk_short : ∀ e, (walk e).length ≤ budget
  routes_disjoint : ∀ {e f x}, x ∈ (walk e).vertices → x ∈ (walk f).vertices → e = f
  no_third_cluster : ∀ {e i x}, x ∈ (walk e).vertices →
    i ≠ source e → i ≠ target e → ¬cluster i x
  covers : ∀ {i j}, i ≠ j →
    ∃ e, (source e = i ∧ target e = j) ∨ (source e = j ∧ target e = i)

namespace SelectedRoutes

variable {V I E : Type} {G : Graph V} {r q : Nat}
    (S : SelectedRoutes (I := I) G E r q)

include S

theorem trimAll : ∃ A : CliqueRoutes (I := I) G E,
    (∀ e, (A.leftSpoke e).length ≤ r) ∧
    (∀ e, (A.rightSpoke e).length ≤ r) ∧
    (∀ e, (A.middle e).length ≤ q) := by
  classical
  let T (e : E) : TrimmedRoute (S.walk e) (S.cluster (S.source e)) (S.cluster (S.target e)) :=
    Classical.choice ((S.walk e).trim (S.left_mem e) (S.right_mem e)
      (fun h => S.distinct e (S.clusters_disjoint (S.left_mem e) h)))
  have lcert (e : E) := S.spoke (S.source e) (T e).left (T e).left_source
  have rcert (e : E) := S.spoke (S.target e) (T e).right (T e).right_target
  let A : CliqueRoutes (I := I) G E := {
    cluster := S.cluster
    center := S.center
    center_mem := S.center_mem
    clusters_disjoint := S.clusters_disjoint
    source := S.source
    target := S.target
    left := fun e => (T e).left
    right := fun e => (T e).right
    beforeRight := fun e => (T e).beforeRight
    leftSpoke := fun e => Classical.choose (lcert e)
    rightSpoke := fun e => Classical.choose (rcert e)
    leftSpoke_inside := fun {e x} h => (Classical.choose_spec (lcert e)).2 x
      (List.mem_cons.mpr (Or.inr h))
    rightSpoke_inside := fun {e x} h => (Classical.choose_spec (rcert e)).2 x
      (List.mem_cons.mpr (Or.inr h))
    middle := fun e => (T e).middle
    lastEdge := fun e => (T e).lastEdge
    middle_avoids := by
      intro e i x hm hcluster
      by_cases hs : i = S.source e
      · subst i
        exact (T e).avoids_source hm hcluster
      · by_cases ht : i = S.target e
        · subst i
          exact (T e).avoids_target hm hcluster
        · exact S.no_third_cluster
            (List.mem_cons.mpr (Or.inr ((T e).middle_mem hm))) hs ht hcluster
    middles_disjoint := fun {e f x} he hf => S.routes_disjoint
      (List.mem_cons.mpr (Or.inr ((T e).middle_mem he)))
      (List.mem_cons.mpr (Or.inr ((T f).middle_mem hf)))
    covers := S.covers
  }
  refine ⟨A, fun e => (Classical.choose_spec (lcert e)).1,
    fun e => (Classical.choose_spec (rcert e)).1, ?_⟩
  intro e
  change (T e).middle.length ≤ q
  have h₁ := (T e).short
  have h₂ := S.walk_short e
  omega

/-- The structural conclusion of §2: selected clusters with no bad triples
and short routes contain a clique minor on at most
(number of clusters) + (number of routes) × (twice radius + route budget)
vertices. -/
theorem smallClique (is : List I) (es : List E) (his : ∀ i, i ∈ is) (hes : ∀ e, e ∈ es) :
    ∃ vs : List V, vs.length ≤ is.length + es.length * (2*r+q) ∧
      HasModel (completeGraph I) G (fun v => v ∈ vs) := by
  obtain ⟨R,hl,hr,hm⟩ := S.trimAll
  obtain ⟨vs,hvs,hin⟩ := R.model_support_bounded is es his hes hl hr hm
  exact ⟨vs,hvs,R.model,hin⟩

end SelectedRoutes

namespace RouteWalk

variable {V : Type} {G : Graph V} {u v z : V}

def append : {u v : V} → RouteWalk G u v → RouteWalk G v z → RouteWalk G u z
  | _, _, .nil _, b => b
  | _, _, .cons he rest, b => .cons he (append rest b)

theorem tailVertices_append (a : RouteWalk G u v) (b : RouteWalk G v z) :
    (a.append b).tailVertices = a.tailVertices ++ b.tailVertices := by
  induction a with
  | nil => rfl
  | cons he rest ih => simp [append, tailVertices, ih]

theorem length_append (a : RouteWalk G u v) (b : RouteWalk G v z) :
    (a.append b).length = a.length + b.length := by
  simp [length, tailVertices_append]

theorem within_append {B : Region V} (a : RouteWalk G u v) (b : RouteWalk G v z)
    (ha : a.Within B) (hb : b.Within B) : (a.append b).Within B := by
  intro x hx
  simp only [vertices, tailVertices_append, List.mem_cons, List.mem_append] at hx
  rcases hx with he | hm | hm
  · exact ha x (List.mem_cons.mpr (Or.inl he))
  · exact ha x (List.mem_cons.mpr (Or.inr hm))
  · exact hb x (List.mem_cons.mpr (Or.inr hm))

def reverse : {u v : V} → RouteWalk G u v → RouteWalk G v u
  | _, _, .nil x => .nil x
  | _, _, .cons (u := x) he rest => (reverse rest).append (.cons (G.symm he) (.nil x))

theorem length_reverse (a : RouteWalk G u v) : a.reverse.length = a.length := by
  induction a with
  | nil => rfl
  | @cons a b z he rest ih =>
    change (rest.reverse.append (.cons (G.symm he) (.nil a))).length =
      (RouteWalk.cons he rest).length
    rw [length_append, ih]
    rfl

theorem within_reverse {B : Region V} (a : RouteWalk G u v) (ha : a.Within B) :
    a.reverse.Within B := by
  induction a with
  | nil => exact ha
  | @cons x y z he rest ih =>
    have hb : rest.Within B := by
      intro a ha'
      exact ha a (List.mem_cons.mpr (Or.inr ha'))
    have hc : (RouteWalk.cons (G.symm he) (.nil x)).Within B := by
      intro a ha'
      simp only [vertices, tailVertices, List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with h | h
      · subst a
        exact ha _ (by simp [vertices, tailVertices])
      · subst a
        exact ha _ (by simp [vertices])
    exact rest.reverse.within_append _ (ih hb) hc

end RouteWalk

/-- Membership in the radius-`r` ball of a seed region while avoiding all
vertices outside the permitted region. -/
def routeBall {V : Type} (G : Graph V) (allowed seeds : Region V)
    (r : Nat) (x : V) : Prop :=
  ∃ a, seeds a ∧
    ∃ w : RouteWalk G a x, w.length ≤ r ∧ w.Within allowed

/-- Short walks through the common ball point concatenate to a legal
route. This justifies the implication from intersecting balls to
already-routed pairs once a maximal greedy family stops. -/
theorem route_of_ball_intersection {V : Type} {G : Graph V}
    {allowed A B : Region V} {r s : Nat} {x : V}
    (ha : routeBall G allowed A r x) (hb : routeBall G allowed B s x) :
    ∃ a b, A a ∧ B b ∧
      ∃ w : RouteWalk G a b, w.length ≤ r+s ∧ w.Within allowed := by
  obtain ⟨a,ha,p,hp,hpa⟩ := ha
  obtain ⟨b,hb,q,hq,hqa⟩ := hb
  refine ⟨a,b,ha,hb,p.append q.reverse,?_, p.within_append _ hpa (q.within_reverse hqa)⟩
  rw [p.length_append, q.length_reverse]
  omega

/-- Pair coverage at termination from the greedy maximality condition.
The external counting argument supplies the common ball point and its
index set; this lemma uses no probability or characterization of balls. -/
theorem all_pairs_routed_at_stop {V I : Type} {G : Graph V}
    {allowed : Region V} {S : I → Region V} {r : Nat} {x : V}
    {chosen : I → Prop} {routed : I → I → Prop}
    (common : ∀ i, chosen i → routeBall G allowed (S i) r x)
    (stop : ∀ i j, chosen i → chosen j → i ≠ j → ¬routed i j →
      ¬∃ a b, S i a ∧ S j b ∧
        ∃ w : RouteWalk G a b, w.length ≤ r+r ∧ w.Within allowed) :
    ∀ i j, chosen i → chosen j → i ≠ j → routed i j := by
  classical
  intro i j hi hj hij
  by_cases h : routed i j
  · exact h
  · exact (stop i j hi hj hij h (route_of_ball_intersection (common i hi) (common j hj))).elim

/-- One index for each unordered pair of distinct vertices of `Fin t`. -/
def StrictRoutePair (t : Nat) := {p : Fin t × Fin t // p.1 < p.2}

def allRoutePairs (t : Nat) : List (Fin t × Fin t) :=
  (List.finRange t).flatMap (fun i => (List.finRange t).map (fun j => (i,j)))

def strictRoutePairs (t : Nat) : List (StrictRoutePair t) :=
  (allRoutePairs t).filterMap
    (fun p => if h : p.1 < p.2 then some ⟨p,h⟩ else none)

theorem mem_strictRoutePairs {t : Nat} (p : StrictRoutePair t) :
    p ∈ strictRoutePairs t := by
  rcases p with ⟨⟨i,j⟩,h⟩
  unfold strictRoutePairs
  refine List.mem_filterMap.mpr ⟨(i,j), ?_,?_⟩
  · exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
  · simp [h]

theorem strictRoutePairs_length (t : Nat) : (strictRoutePairs t).length ≤ t*t := by
  unfold strictRoutePairs
  have h := List.length_filterMap_le
    (f := fun p : Fin t × Fin t => if hp : p.1 < p.2 then some (⟨p,hp⟩ : StrictRoutePair t) else none)
    (l := allRoutePairs t)
  refine Nat.le_trans h ?_
  unfold allRoutePairs
  have h' := CliqueRoutes.flatMap_length_bounded (List.finRange t)
    (fun i => (List.finRange t).map (fun j => (i,j))) (bound := t) (by simp)
  simpa using h'

theorem SelectedRoutes.smallClique_quadratic {V : Type} {G : Graph V} {t r : Nat}
    (S : SelectedRoutes (I := Fin t) G (StrictRoutePair t) r (2*r)) :
    ∃ vs : List V, vs.length ≤ t + t*t*(4*r) ∧
      HasModel (completeGraph (Fin t)) G (fun v => v ∈ vs) := by
  obtain ⟨vs,hv,hm⟩ := S.smallClique (List.finRange t) (strictRoutePairs t)
    (by simp) mem_strictRoutePairs
  refine ⟨vs, Nat.le_trans hv ?_, hm⟩
  simp only [List.length_finRange, show 2*r+2*r = 4*r by omega]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (4*r) (strictRoutePairs_length t)) t

/-- A route carrying one prescribed pair label. -/
structure LabeledRoute {V I E : Type} (G : Graph V) (clusters : I → Region V)
    (source target : E → I) (q : Nat) (active : Region V) where
  label : E
  left : V
  right : V
  left_mem : clusters (source label) left
  right_mem : clusters (target label) right
  walk : RouteWalk G left right
  short : walk.length ≤ q
  active_walk : walk.Within active

namespace LabeledRoute

variable {V I E : Type} {G : Graph V} {S : I → Region V} {src dst : E → I} {q : Nat} {active : Region V}

def used (routes : List (LabeledRoute G S src dst q active)) : List V :=
  routes.flatMap (fun p => p.walk.vertices)

theorem used_length (routes : List (LabeledRoute G S src dst q active)) :
    (used routes).length ≤ routes.length*(q+1) := by
  apply CliqueRoutes.flatMap_length_bounded
  intro p _
  have h := p.short
  simp only [RouteWalk.vertices, List.length_cons]
  exact Nat.add_le_add_right h 1

theorem mem_used {routes : List (LabeledRoute G S src dst q active)} {v : V} :
    v ∈ used routes ↔ ∃ p ∈ routes, v ∈ p.walk.vertices := List.mem_flatMap

end LabeledRoute

/-- The greedy invariant: there is at most one route for each label, and
routes with different labels are vertex-disjoint. -/
structure Routing {V I E : Type} (G : Graph V) (S : I → Region V)
    (source target : E → I) (q : Nat) (active : Region V) where
  routes : List (LabeledRoute G S source target q active)
  distinct : (routes.map LabeledRoute.label).Nodup
  disjoint : ∀ {p p' : LabeledRoute G S source target q active} {x : V},
    p ∈ routes → p' ∈ routes → x ∈ p.walk.vertices → x ∈ p'.walk.vertices →
    p.label = p'.label

namespace Routing

variable {V I E : Type} {G : Graph V} {S : I → Region V}
    {src dst : E → I} {q : Nat} {active : Region V}

def empty : Routing G S src dst q active where
  routes := []
  distinct := by simp
  disjoint := by simp

def extend (F : Routing G S src dst q active) (p : LabeledRoute G S src dst q active)
    (fresh : p.label ∉ F.routes.map LabeledRoute.label)
    (disjoint : p.walk.Within (fun v => v ∉ LabeledRoute.used F.routes)) :
    Routing G S src dst q active where
  routes := p :: F.routes
  distinct := List.nodup_cons.mpr ⟨fresh,F.distinct⟩
  disjoint := by
    intro a b x ha hb hxa hxb
    rcases List.mem_cons.mp ha with h | h <;> rcases List.mem_cons.mp hb with h' | h'
    · subst a
      subst b
      rfl
    · subst a
      exact (disjoint x hxa (LabeledRoute.mem_used.mpr ⟨b,h',hxb⟩)).elim
    · subst b
      exact (disjoint x hxb (LabeledRoute.mem_used.mpr ⟨a,h,hxa⟩)).elim
    · exact F.disjoint h h' hxa hxb

def routed (F : Routing G S src dst q active) (e : E) : Prop :=
  e ∈ F.routes.map LabeledRoute.label

def canAdd (F : Routing G S src dst q active) (e : E) : Prop :=
  ∃ p : LabeledRoute G S src dst q active,
    p.label = e ∧ p.walk.Within (fun v => v ∉ LabeledRoute.used F.routes)

def Extends (F F' : Routing G S src dst q active) : Prop := ∀ ⦃p⦄, p ∈ F.routes → p ∈ F'.routes

theorem Extends.refl (F : Routing G S src dst q active) : F.Extends F := fun {_} hp => hp

theorem Extends.trans {F F' F'' : Routing G S src dst q active}
    (h : F.Extends F') (h' : F'.Extends F'') : F.Extends F'' := fun {_} hp => h' (h hp)

theorem Extends.routed {F F' : Routing G S src dst q active} (h : F.Extends F') {e : E}
    (he : F.routed e) : F'.routed e := by
  obtain ⟨p,hp,hpe⟩ := List.mem_map.mp he
  exact List.mem_map.mpr ⟨p,h hp,hpe⟩

theorem Extends.canAdd {F F' : Routing G S src dst q active} (h : F.Extends F') {e : E}
    (he : F'.canAdd e) : F.canAdd e := by
  obtain ⟨p,hp,hw⟩ := he
  refine ⟨p,hp,?_⟩
  intro x hx hused
  obtain ⟨a,ha,hax⟩ := LabeledRoute.mem_used.mp hused
  exact hw x hx (LabeledRoute.mem_used.mpr ⟨a,h ha,hax⟩)

/-- Scan the route labels once. A route impossible at its turn remains
impossible after adding more forbidden vertices, so no repeat is needed. -/
theorem extend_greedily (labels : List E) (F : Routing G S src dst q active) :
    ∃ F' : Routing G S src dst q active, F.Extends F' ∧
      F'.routes.length ≤ F.routes.length + labels.length ∧
      ∀ e ∈ labels, F'.routed e ∨ ¬F'.canAdd e := by
  classical
  induction labels generalizing F with
  | nil => exact ⟨F,Extends.refl F,by simp,by simp⟩
  | cons e es ih =>
    by_cases possible : ¬ F.routed e ∧ F.canAdd e
    · obtain ⟨p,hpe,hw⟩ := possible.2
      have fresh : p.label ∉ F.routes.map LabeledRoute.label := by
        rw [hpe]
        exact possible.1
      let F₁ := F.extend p fresh hw
      have hext : F.Extends F₁ := fun {_} hp => List.mem_cons.mpr (Or.inr hp)
      obtain ⟨F',hF',hs,hm⟩ := ih F₁
      refine ⟨F',hext.trans hF',?_,?_⟩
      · change F'.routes.length ≤ F.routes.length + es.length+1
        change F'.routes.length ≤ F.routes.length+1+es.length at hs
        omega
      · intro a ha
        rcases List.mem_cons.mp ha with h | h
        · subst a
          exact Or.inl (hF'.routed (List.mem_map.mpr ⟨p,List.mem_cons_self, hpe⟩))
        · exact hm a h
    · obtain ⟨F',hF',hs,hm⟩ := ih F
      refine ⟨F',hF',by simp only [List.length_cons]; omega,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · subst a
        by_cases hr : F.routed e
        · exact Or.inl (hF'.routed hr)
        · exact Or.inr (fun hc => possible ⟨hr,hF'.canAdd hc⟩)
      · exact hm a h

theorem greedy (labels : List E) :
    ∃ F : Routing G S src dst q active,
      (LabeledRoute.used F.routes).length ≤ labels.length*(q+1) ∧
      ∀ e ∈ labels, F.routed e ∨ ¬F.canAdd e := by
  obtain ⟨F,_,hs,hm⟩ := extend_greedily labels (empty (G := G) (S := S) (src := src) (dst := dst) (q := q))
  simp only [empty, List.length_nil, Nat.zero_add] at hs
  exact ⟨F,Nat.le_trans (LabeledRoute.used_length F.routes) (Nat.mul_le_mul_right (q+1) hs),hm⟩

/-- If the pair's seed balls meet outside the used set, maximality forces
the pair to have been routed. The length budget allows concatenating
two radius-r walks. -/
theorem routed_of_ball_intersection {r : Nat} (F : Routing G S src dst (r+r) active)
    {e : E} {x : V}
    (maximal : F.routed e ∨ ¬F.canAdd e)
    (ha : routeBall G (fun v => active v ∧ v ∉ LabeledRoute.used F.routes) (S (src e)) r x)
    (hb : routeBall G (fun v => active v ∧ v ∉ LabeledRoute.used F.routes) (S (dst e)) r x) :
    F.routed e := by
  rcases maximal with h | h
  · exact h
  · obtain ⟨a,b,ha,hb,w,hs,hw⟩ := route_of_ball_intersection ha hb
    exact (h ⟨⟨e,a,b,ha,hb,w,hs,fun v hv => (hw v hv).1⟩,rfl,fun v hv => (hw v hv).2⟩).elim

end Routing

theorem routeBall_mono {V : Type} {G : Graph V}
    {allowed seeds : Region V} {r s : Nat} {x : V} (hrs : r ≤ s)
    (h : routeBall G allowed seeds r x) : routeBall G allowed seeds s x := by
  obtain ⟨a,ha,w,hw,hw'⟩ := h
  exact ⟨a,ha,w,Nat.le_trans hw hrs,hw'⟩

theorem routeBall_step {V : Type} {G : Graph V} {allowed seeds : Region V}
    {r : Nat} {x y : V} (h : routeBall G allowed seeds r x) (he : G.adj x y)
    (hy : allowed y) : routeBall G allowed seeds (r+1) y := by
  obtain ⟨a,ha,w,hw,hw'⟩ := h
  let e : RouteWalk G x y := .cons he (.nil y)
  refine ⟨a,ha,w.append e, ?_, w.within_append e hw' ?_⟩
  · rw [w.length_append]
    exact Nat.add_le_add_right hw 1
  · intro v hv
    have hxy : v = x ∨ v = y := by
      simpa [e, RouteWalk.vertices, RouteWalk.tailVertices] using hv
    rcases hxy with h | h
    · subst v
      exact hw' x (List.mem_cons.mpr w.end_mem)
    · subst v
      exact hy

theorem routeBall_zero {V : Type} {G : Graph V} {allowed seeds : Region V} {x : V} :
    routeBall G allowed seeds 0 x ↔ seeds x ∧ allowed x := by
  constructor
  · intro h
    obtain ⟨a,ha,w,hw,hw'⟩ := h
    cases w with
    | nil _ => exact ⟨ha,hw' _ (by simp [RouteWalk.vertices])⟩
    | cons he rest => simp [RouteWalk.length, RouteWalk.tailVertices] at hw
  · rintro ⟨ha,hb⟩
    refine ⟨x,ha,.nil x,Nat.le_refl 0,?_⟩
    intro v hv
    have he : v = x := by simpa [RouteWalk.vertices, RouteWalk.tailVertices] using hv
    subst v
    exact hb

/-- The enumerated ball of radius r in the induced graph on F minus W. -/
noncomputable def ballList {V : Type} (G : Graph V) (F W : List V)
    (seeds : Region V) (r : Nat) : List V :=
  selectVertices (routeBall G (fun v => v ∈ F ∧ v ∉ W) seeds r) F

theorem ballList_sublist {V : Type} (G : Graph V) (F W : List V) (seeds : Region V) (r : Nat) :
    (ballList G F W seeds r).Sublist F := selectVertices_sublist _ _

theorem mem_ballList {V : Type} {G : Graph V} {F W : List V} {seeds : Region V} {r : Nat} {x : V} :
    x ∈ ballList G F W seeds r ↔ routeBall G (fun v => v ∈ F ∧ v ∉ W) seeds r x := by
  refine mem_selectVertices.trans ⟨And.right,?_⟩
  intro h
  obtain ⟨a,ha,w,hw,hwithin⟩ := h
  exact ⟨(hwithin x (List.mem_cons.mpr w.end_mem)).1, a,ha,w,hw,hwithin⟩

theorem ballList_length_mono {V : Type} {G : Graph V} {F W : List V} {seeds : Region V} {r s : Nat}
    (hF : F.Nodup) (hrs : r ≤ s) : (ballList G F W seeds r).length ≤ (ballList G F W seeds s).length :=
  ((ballList_sublist G F W seeds r).nodup hF).length_le_of_subset
    (fun _ hx => mem_ballList.mpr (routeBall_mono hrs (mem_ballList.mp hx)))

theorem ballList_surviving_neighborhood {V : Type}
    {G : Graph V} {F W : List V} {seeds : Region V} {r : Nat} (hF : F.Nodup) :
    (closedNbd G F (ballList G F W seeds r)).length ≤
      (ballList G F W seeds (r+1)).length + W.length := by
  classical
  let B := ballList G F W seeds r
  have hn := (closedNbd_sublist G F B).nodup hF
  rw [← List.length_append]
  apply hn.length_le_of_subset
  intro x hx
  change x ∈ selectVertices (fun v => v ∈ B ∨ ∃ u ∈ B, G.adj u v) F at hx
  obtain ⟨hxF,hclose⟩ := mem_selectVertices.mp hx
  by_cases hW : x ∈ W
  · exact List.mem_append_right _ hW
  · apply List.mem_append_left
    apply mem_ballList.mpr
    rcases hclose with hxB | ⟨v,hv,hvx⟩
    · exact routeBall_mono (Nat.le_succ _) (mem_ballList.mp hxB)
    · exact routeBall_step (mem_ballList.mp hv) hvx ⟨hxF,hW⟩

/-- The robust ball estimate of §2 at the finite-graph level. The
expansion rate is p/q. The `enough` inequality is the numerical lower
bound on radius needed to pass the threshold. -/
theorem robust_ball_growth {V : Type} {G : Graph V} {F W : List V}
    {seeds : Region V} {r p q limit : Nat} (hF : F.Nodup)
    (allowed : 2*q*W.length ≤ p*(ballList G F W seeds 0).length)
    (expands : ∀ B : List V, B.Sublist F → B.length ≤ limit →
      p*B.length ≤ q*((closedNbd G F B).length - B.length))
    (enough : (2*q)^r*limit < (2*q+p)^r*(ballList G F W seeds 0).length) :
    limit < (ballList G F W seeds r).length := by
  let size (i : Nat) := (ballList G F W seeds i).length
  have grow : ∀ i < r, size i ≤ limit → (2*q+p)*size i ≤ (2*q)*size (i+1) := by
    intro i _ hi
    let B := ballList G F W seeds i
    have hsub : B.Sublist F := ballList_sublist G F W seeds i
    have hexpand := expands B hsub hi
    have hdel := Nat.le_trans allowed (Nat.mul_le_mul_left p (ballList_length_mono
      (G := G) (W := W) (seeds := seeds) hF (Nat.zero_le i)))
    have hclose := ballList_surviving_neighborhood (G := G) (W := W) (seeds := seeds) (r := i) hF
    have hbg := closedNbd_order_ge (G := G) hF hsub
    apply robust_step hexpand hdel
    change B.length + ((closedNbd G F B).length - B.length) ≤ size (i+1) + W.length
    change (closedNbd G F B).length ≤ size (i+1) + W.length at hclose
    omega
  obtain ⟨i,hi,hlarge⟩ := ball_exceeds_threshold grow enough
  exact Nat.lt_of_lt_of_le hlarge (ballList_length_mono hF hi)

private theorem count_injective_hits {I V : Type} {l : List I} {bag : List V}
    {P : I → V → Prop} (hnd : l.Nodup)
    (hits : ∀ i ∈ l, ∃ v ∈ bag, P i v)
    (unique : ∀ {i j v}, P i v → P j v → i = j) : l.length ≤ bag.length := by
  classical
  have H : ∃ vs : List V, vs.length = l.length ∧ vs.Nodup ∧
      ∀ v ∈ vs, v ∈ bag ∧ ∃ i ∈ l, P i v := by
    induction l with
    | nil => exact ⟨[],rfl,by simp,by simp⟩
    | cons a l ih =>
      obtain ⟨v,hv,hav⟩ := hits a (by simp)
      obtain ⟨vs,hlen,hvs,hrep⟩ := ih (List.nodup_cons.mp hnd).2
        (fun i hi => hits i (List.mem_cons.mpr (Or.inr hi)))
      refine ⟨v::vs,by simp [hlen],List.nodup_cons.mpr ⟨?_,hvs⟩,?_⟩
      · intro hv'
        obtain ⟨_,i,hi,hiv⟩ := hrep v hv'
        have hv' := unique hav hiv
        exact (List.nodup_cons.mp hnd).1 (hv' ▸ hi)
      · intro v' hv'
        rcases List.mem_cons.mp hv' with he | hm
        · subst v'
          exact ⟨hv,a,by simp,hav⟩
        · obtain ⟨hb,i,hi,hiv⟩ := hrep v' hm
          exact ⟨hb,i,List.mem_cons.mpr (Or.inr hi),hiv⟩
  obtain ⟨vs,hlen,hvs,hrep⟩ := H
  have h := hvs.length_le_of_subset (fun v hv => (hrep v hv).1)
  omega

private theorem route_select_map {V I : Type} (P : Region I) (f : V → I) (xs : List V) :
    selectVertices P (xs.map f) = (selectVertices (fun v => P (f v)) xs).map f := by
  classical
  induction xs with
  | nil => simp
  | cons v xs ih => by_cases h : P (f v) <;> simp [selectVertices_cons, h, ih]

/-- A centroid bag for any list of designated vertices. Each component
remaining after removal of the bag contains at most half the designations. -/
theorem TreeDecomposition.marked_centroid {V I : Type} {G : Graph V} {R : Region V} {w : Nat}
    (d : TreeDecomposition G R w) (ind : List I) (cen : I → V) :
    ∃ x, ∀ u : V, R u → u ∉ d.bag x →
      2*(selectVertices (fun i => Reach G (fun v => R v ∧ v ∉ d.bag x) u (cen i)) ind).length
        ≤ ind.length := by
  classical
  let B := Fin (d.order+1)
  let nodes := List.finRange (d.order+1)
  let mark (v : V) : B := if hv : R v then Classical.choose (d.covers hv) else ⟨0,by omega⟩
  have hmark (v : V) (hv : R v) : v ∈ d.bag (mark v) := by
    simpa [mark,hv] using Classical.choose_spec (d.covers hv)
  have hn : nodes ≠ [] := fun h => by
    have hm := List.mem_finRange (⟨0,by omega⟩ : B)
    change _ ∈ nodes at hm
    rw [h] at hm
    simp at hm
  obtain ⟨x,hx⟩ := weightedTreeCentroid d.tree nodes (ind.map (mark ∘ cen))
    hn List.mem_finRange d.connected (fun he => d.acyclic he)
  refine ⟨x, ?_⟩
  intro u hu hub
  have hum : mark u ≠ x := fun he => hub (he ▸ hmark u hu)
  obtain ⟨y,_,hy⟩ := (treeSide_neighbor (d.connected x (mark u))).resolve_left hum
  have bridge {a b : V} (ha : R a ∧ a ∉ d.bag x) (hb : R b ∧ b ∉ d.bag x)
      (e : G.adj a b) : Reach d.tree (fun z => z ≠ x) (mark a) (mark b) := by
    obtain ⟨z,haz,hbz⟩ := d.edge_covered ha.1 hb.1 e
    have p := (d.trace a (mark a) z (hmark a ha.1) haz).mono (S := fun z => z ≠ x)
      (fun {_} hv hvx => ha.2 (hvx ▸ hv))
    have q := (d.trace b (mark b) z (hmark b hb.1) hbz).mono (S := fun z => z ≠ x)
      (fun {_} hv hvx => hb.2 (hvx ▸ hv))
    exact p.trans q.reverse
  have step {v : V} (p : Reach G (fun z => R z ∧ z ∉ d.bag x) u v) :
      TreeSide d.tree x y (mark v) := by
    induction p with
    | refl _ => exact hy
    | step p he htarget ih => exact ih.trans (bridge p.target htarget he)
  have hlen :
      (selectVertices (fun i => Reach G (fun v => R v ∧ v ∉ d.bag x) u (cen i)) ind).length
        ≤ (selectVertices (fun i => TreeSide d.tree x y ((mark ∘ cen) i)) ind).length :=
    (selectVertices_mono (fun _ _ hz => step hz)).length_le
  have h := hx y
  rw [route_select_map, List.length_map, List.length_map] at h
  omega

/-- Coverage of all pairs by disjoint middle routes. Spokes stay within
their corresponding clusters, but routes may cross other clusters. -/
structure CrossingRoutes {V I : Type} (G : Graph V) (E : Type) where
  cluster : I → Region V
  center : I → V
  center_mem : ∀ i, cluster i (center i)
  clusters_disjoint : ∀ {i j x}, cluster i x → cluster j x → i = j
  source : E → I
  target : E → I
  left : E → V
  right : E → V
  leftSpoke : ∀ e, RouteWalk G (center (source e)) (left e)
  rightSpoke : ∀ e, RouteWalk G (center (target e)) (right e)
  leftWithin : ∀ e, (leftSpoke e).Within (cluster (source e))
  rightWithin : ∀ e, (rightSpoke e).Within (cluster (target e))
  walk : ∀ e, RouteWalk G (left e) (right e)
  disjoint : ∀ {a b v}, v ∈ (walk a).vertices → v ∈ (walk b).vertices → a = b
  covers : ∀ {i j}, i ≠ j →
    ∃ e, (source e = i ∧ target e = j) ∨ (source e = j ∧ target e = i)

theorem RouteWalk.toReachWithin {V : Type} {G : Graph V} {u v : V} {P : Region V}
    (a : RouteWalk G u v) (h : a.Within P) : Reach G P u v :=
  a.reach (h u (List.mem_cons_self ..)) (fun {_} hv => h _ (List.mem_cons.mpr (Or.inr hv)))

namespace CrossingRoutes

variable {V I E : Type} {G : Graph V} (F : CrossingRoutes (I := I) G E)

noncomputable def pickPair (i j : I) (hne : i ≠ j) : E :=
  Classical.choose (F.covers hne)

theorem pickPair_ends (i j : I) (hne : i ≠ j) :
    (F.source (F.pickPair i j hne) = i ∧ F.target (F.pickPair i j hne) = j) ∨
      (F.source (F.pickPair i j hne) = j ∧ F.target (F.pickPair i j hne) = i) :=
  Classical.choose_spec (F.covers hne)

theorem pickPair_inj {i j k : I} {hj : i ≠ j} {hk : i ≠ k}
    (h : F.pickPair i j hj = F.pickPair i k hk) : j = k := by
  have h₁ := F.pickPair_ends i j hj
  have h₂ := F.pickPair_ends i k hk
  rw [h] at h₁
  rcases h₁ with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;> rcases h₂ with ⟨hs',ht'⟩ | ⟨hs',ht'⟩
  · exact ht.symm.trans ht'
  · exact (hj (ht'.symm.trans ht)).elim
  · exact (hj (hs'.symm.trans hs)).elim
  · exact hs.symm.trans hs'

theorem connect_avoiding {R : Region V} (bag : List V) (e : E)
    (ls : (F.leftSpoke e).Within R) (rs : (F.rightSpoke e).Within R)
    (ms : (F.walk e).Within R)
    (lc : ∀ v, F.cluster (F.source e) v → v ∉ bag)
    (rc : ∀ v, F.cluster (F.target e) v → v ∉ bag)
    (mc : ∀ v ∈ (F.walk e).vertices, v ∉ bag) :
    Reach G (fun v => R v ∧ v ∉ bag) (F.center (F.source e)) (F.center (F.target e)) := by
  have a := (F.leftSpoke e).toReachWithin
    (P := fun v => R v ∧ v ∉ bag) (fun v hv => ⟨ls v hv,lc v (F.leftWithin e v hv)⟩)
  have b := (F.walk e).toReachWithin
    (P := fun v => R v ∧ v ∉ bag) (fun v hv => ⟨ms v hv,mc v hv⟩)
  have c := (F.rightSpoke e).toReachWithin
    (P := fun v => R v ∧ v ∉ bag) (fun v hv => ⟨rs v hv,rc v (F.rightWithin e v hv)⟩)
  exact a.trans (b.trans c.reverse)

/-- A small support with at least 4w+1 crossing routes' centers cannot
have a width-w bag decomposition. After a centroid bag is removed, a
fixed unused center is separated from at most w centers via hit clusters
and at most w more via hit, pairwise disjoint routes. -/
theorem no_decomposition {R : Region V} {w : Nat} (ind : List I) (hnd : ind.Nodup)
    (hlarge : 4*w < ind.length) (active : ∀ i ∈ ind, R (F.center i))
    (leftIn : ∀ e, (F.leftSpoke e).Within R)
    (rightIn : ∀ e, (F.rightSpoke e).Within R) (walkIn : ∀ e, (F.walk e).Within R) :
    ¬Nonempty (TreeDecomposition G R w) := by
  classical
  rintro ⟨d⟩
  obtain ⟨x,hx⟩ := d.marked_centroid ind F.center
  let bag := d.bag x
  have hb : bag.length ≤ w := d.bound x
  let BadC (i : I) := ∃ v ∈ bag, F.cluster i v
  let badC := selectVertices BadC ind
  let goodC := selectVertices (fun i => ¬BadC i) ind
  have badClen : badC.length ≤ bag.length :=
    count_injective_hits ((selectVertices_sublist _ _).nodup hnd)
      (fun _ hi => (mem_selectVertices.mp hi).2) F.clusters_disjoint
  have Cpart : goodC.length + badC.length = ind.length :=
    selectVertices_length_partition (fun i _ => (Classical.em (BadC i)).symm)
      (fun _ _ h => h.1 h.2)
  have goodCpos : 0 < goodC.length := by omega
  obtain ⟨i,hi⟩ : ∃ i, i ∈ goodC := by
    cases h : goodC with
    | nil => simp [h] at goodCpos
    | cons a as => exact ⟨a,by simp⟩
  have clear {j : I} (hj : j ∈ goodC) : ∀ v, F.cluster j v → v ∉ bag := by
    intro v hv hvm
    exact (mem_selectVertices.mp hj).2 ⟨v,hvm,hv⟩
  let BadP (j : I) := ∃ h : i ≠ j, ∃ v ∈ bag, v ∈ (F.walk (F.pickPair i j h)).vertices
  let badP := selectVertices BadP goodC
  let goodP := selectVertices (fun j => ¬BadP j) goodC
  have badPlen : badP.length ≤ bag.length := by
    apply count_injective_hits (P := fun j v => ∃ h : i ≠ j, v ∈ (F.walk (F.pickPair i j h)).vertices)
      ((selectVertices_sublist _ _).nodup ((selectVertices_sublist _ _).nodup hnd))
    · intro j hj
      obtain ⟨h,v,hvb,hv⟩ := (mem_selectVertices.mp hj).2
      exact ⟨v,hvb,h,hv⟩
    · rintro a b v ⟨ha,hav⟩ ⟨hb,hbv⟩
      exact F.pickPair_inj (F.disjoint hav hbv)
  have Ppart : goodP.length + badP.length = goodC.length :=
    selectVertices_length_partition (fun j _ => (Classical.em (BadP j)).symm)
      (fun _ _ h => h.1 h.2)
  have centerActive := active i (mem_selectVertices.mp hi).1
  have centerAvoid := clear hi (F.center i) (F.center_mem i)
  have hsubset : goodP ⊆ selectVertices
      (fun j => Reach G (fun v => R v ∧ v ∉ bag) (F.center i) (F.center j)) ind := by
    intro j hj
    have hG : j ∈ goodC := (mem_selectVertices.mp hj).1
    have hbad : ¬BadP j := (mem_selectVertices.mp hj).2
    apply mem_selectVertices.mpr
    refine ⟨(mem_selectVertices.mp hG).1,?_⟩
    by_cases he : i = j
    · subst j
      exact .refl ⟨centerActive,centerAvoid⟩
    · let e := F.pickPair i j he
      have hwc : ∀ v ∈ (F.walk e).vertices, v ∉ bag := fun v hv hvm => hbad ⟨he,v,hvm,hv⟩
      rcases F.pickPair_ends i j he with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · change F.source e = i at hl
        change F.target e = j at hr
        have hc := F.connect_avoiding bag e (leftIn e) (rightIn e) (walkIn e)
          (by rw [hl]; exact clear hi) (by rw [hr]; exact clear hG) hwc
        simpa only [hl,hr] using hc
      · change F.source e = j at hl
        change F.target e = i at hr
        have hc := F.connect_avoiding bag e (leftIn e) (rightIn e) (walkIn e)
          (by rw [hl]; exact clear hG) (by rw [hr]; exact clear hi) hwc
        simpa only [hl,hr] using hc.reverse
  have hlen := ((selectVertices_sublist _ _).nodup
    ((selectVertices_sublist _ _).nodup hnd)).length_le_of_subset hsubset
  have hcent := hx (F.center i) centerActive centerAvoid
  change goodP.length ≤ (selectVertices
    (fun j => Reach G (fun v => R v ∧ v ∉ d.bag x) (F.center i) (F.center j)) ind).length at hlen
  omega

def supportVertices (ind : List I) (es : List E) : List V := ind.map F.center ++
  es.flatMap (fun e => (F.leftSpoke e).tailVertices ++
    (F.rightSpoke e).tailVertices ++ (F.walk e).vertices)

/-- The high-width support needs no conflict-free sample. Crossing the
wrong cluster does not hurt the centroid obstruction. -/
theorem smallWidthSupport {w r q : Nat} (ind : List I) (es : List E) (hnd : ind.Nodup)
    (hallI : ∀ i, i ∈ ind) (hallE : ∀ e, e ∈ es) (hlarge : 4*w < ind.length)
    (leftShort : ∀ e, (F.leftSpoke e).length ≤ r)
    (rightShort : ∀ e, (F.rightSpoke e).length ≤ r) (walkShort : ∀ e, (F.walk e).length ≤ q) :
    (F.supportVertices ind es).length ≤ ind.length + es.length*(2*r+q+1) ∧
      ¬Nonempty (TreeDecomposition G (fun v => v ∈ F.supportVertices ind es) w) := by
  constructor
  · simp only [supportVertices, List.length_append, List.length_map]
    apply Nat.add_le_add_left
    apply CliqueRoutes.flatMap_length_bounded
    intro e _
    have h₁ := leftShort e
    have h₂ := rightShort e
    have h₃ := walkShort e
    simp only [RouteWalk.length] at h₁ h₂ h₃
    simp only [List.length_append, RouteWalk.vertices, List.length_cons]
    omega
  · have center_in (i : I) : F.center i ∈ F.supportVertices ind es :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i,hallI i,rfl⟩)
    apply F.no_decomposition ind hnd hlarge (fun i _ => center_in i)
    · intro e v hv
      rcases List.mem_cons.mp hv with he | ht
      · simpa only [he] using center_in (F.source e)
      · exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨e,hallE e,List.mem_append_left _ (List.mem_append_left _ ht)⟩)
    · intro e v hv
      rcases List.mem_cons.mp hv with he | ht
      · simpa only [he] using center_in (F.target e)
      · exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨e,hallE e,List.mem_append_left _ (List.mem_append_right _ ht)⟩)
    · intro e v hv
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨e,hallE e,List.mem_append_right _ hv⟩)

theorem supportWithin {R : Region V} (ind : List I) (es : List E)
    (cen : ∀ i, R (F.center i))
    (lhs : ∀ e, (F.leftSpoke e).Within R) (rhs : ∀ e, (F.rightSpoke e).Within R)
    (walks : ∀ e, (F.walk e).Within R) :
    ∀ v ∈ F.supportVertices ind es, R v := by
  intro v hv
  rcases List.mem_append.mp hv with hc | hw
  · obtain ⟨i,_,hiv⟩ := List.mem_map.mp hc
    exact hiv ▸ cen i
  · obtain ⟨e,_,hm⟩ := List.mem_flatMap.mp hw
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact lhs e v (List.mem_cons.mpr (Or.inr hm))
      · exact rhs e v (List.mem_cons.mpr (Or.inr hm))
    · exact walks e v hm

end CrossingRoutes

private noncomputable def yesCount {A : Type} (P : Region A) (a : A) : Nat :=
  @ite _ (P a) (Classical.propDecidable (P a)) 1 0

private theorem yesCount_sum {A : Type} (P : Region A) (xs : List A) :
    (xs.map (yesCount P)).sum = (selectVertices P xs).length := by
  classical
  induction xs with
  | nil => simp
  | cons a as ih =>
    by_cases h : P a <;> simp [yesCount,h,selectVertices_cons,ih,Nat.add_comm]

private theorem mapSum_bound {A : Type} (f : A → Nat) (L : List A) (bound : Nat)
    (h : ∀ a ∈ L, f a ≤ bound) : (L.map f).sum ≤ L.length*bound := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem mapSum_lower_bound {A : Type} (f : A → Nat) (L : List A) (bound : Nat)
    (h : ∀ a ∈ L, bound ≤ f a) : L.length*bound ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Double counting vertex-cluster incidence. Used both when choosing a
cluster's single seed and to find a common point for many surviving balls. -/
theorem shared_incidence {V I : Type} (vs : List V) (is : List I) (B : I → Region V)
    {a b : Nat} (large : ∀ i ∈ is, a ≤ (selectVertices (B i) vs).length)
    (over : vs.length*b < is.length*a) :
    ∃ v ∈ vs, b < (selectVertices (fun i => B i v) is).length := by
  classical
  by_cases h : ∃ v ∈ vs, b < (selectVertices (fun i => B i v) is).length
  · exact h
  · exfalso
    let f (i : I) (v : V) := yesCount (B i) v
    have hin (i : I) : (vs.map (f i)).sum = (selectVertices (B i) vs).length :=
      yesCount_sum (B i) vs
    have hout (v : V) : (is.map (fun i => f i v)).sum =
        (selectVertices (fun i => B i v) is).length :=
      yesCount_sum (fun i => B i v) is
    have hlow := mapSum_lower_bound (fun i => (vs.map (f i)).sum) is a
      (fun i hi => (hin i).symm ▸ large i hi)
    have hhigh := mapSum_bound (fun v => (is.map (fun i => f i v)).sum) vs b
      (fun v hv => (hout v).symm ▸ Nat.le_of_not_gt (fun hc => h ⟨v,hv,hc⟩))
    rw [double_count is vs f] at hlow
    omega

def routePairSource {n : Nat} (p : StrictRoutePair n) : Fin n := p.val.1

def routePairTarget {n : Nat} (p : StrictRoutePair n) : Fin n := p.val.2

/-- Restrict a greedy route system to a sorted list of clusters whose
surviving balls share a point, and take its small high-width support. -/
theorem Routing.crossing_width_of_shared_point {V : Type} {G : Graph V}
    {host : List V} {w r ℓ : Nat} {C : Fin ℓ → Region V}
    (F : Routing G C routePairSource routePairTarget (r+r) (fun v => v ∈ host))
    (hhost : host.Nodup)
    (maximal : ∀ p, F.routed p ∨ ¬F.canAdd p)
    (centers : Fin ℓ → V) (center_mem : ∀ i, C i (centers i))
    (cluster_active : ∀ i v, C i v → v ∈ host)
    (cl_disj : ∀ {i j v}, C i v → C j v → i = j)
    (spokes : ∀ i v, C i v → ∃ p : RouteWalk G (centers i) v, p.length ≤ r ∧ p.Within (C i))
    (is : List (Fin ℓ)) (ordered : is.Pairwise (· < ·)) (enough : 4*w < is.length)
    (x : V) (common : ∀ i ∈ is,
      routeBall G (fun v => v ∈ host ∧ v ∉ LabeledRoute.used F.routes) (C i) r x) :
    ∃ Y : List V, Y.Sublist host ∧ Y.length ≤ is.length + is.length*is.length*(4*r+1) ∧
      ¬Nonempty (TreeDecomposition G (fun v => v ∈ Y) w) := by
  classical
  let N := is.length
  let idx (i : Fin N) := is[i.val]
  have idx_mem (i : Fin N) : idx i ∈ is := List.getElem_mem _
  have idx_mono {i j : Fin N} (hij : i < j) : idx i < idx j :=
    List.pairwise_iff_getElem.mp ordered i.val j.val i.isLt j.isLt hij
  have idx_inj (i j : Fin N) (h : idx i = idx j) : i = j := by
    by_cases hij : i = j
    · exact hij
    · by_cases hlt : i < j
      · exact (Fin.lt_irrefl _ (h ▸ idx_mono hlt)).elim
      · have hg : j < i := by omega
        exact (Fin.lt_irrefl _ (h.symm ▸ idx_mono hg)).elim
  let eidx (e : StrictRoutePair N) : StrictRoutePair ℓ :=
    ⟨(idx (routePairSource e),idx (routePairTarget e)),idx_mono e.property⟩
  have route_found (e : StrictRoutePair N) :
      ∃ p ∈ F.routes, p.label = eidx e :=
    List.mem_map.mp (F.routed_of_ball_intersection (maximal (eidx e))
      (common _ (idx_mem _)) (common _ (idx_mem _)))
  let path (e : StrictRoutePair N) := Classical.choose (route_found e)
  have path_mem (e : StrictRoutePair N) : path e ∈ F.routes := (Classical.choose_spec (route_found e)).1
  have path_label (e : StrictRoutePair N) : (path e).label = eidx e :=
    (Classical.choose_spec (route_found e)).2
  have hleft (e : StrictRoutePair N) : C (idx (routePairSource e)) (path e).left := by
    have h := (path e).left_mem
    rw [path_label] at h
    exact h
  have hright (e : StrictRoutePair N) : C (idx (routePairTarget e)) (path e).right := by
    have h := (path e).right_mem
    rw [path_label] at h
    exact h
  have lc (e : StrictRoutePair N) := spokes _ _ (hleft e)
  have rc (e : StrictRoutePair N) := spokes _ _ (hright e)
  let X : CrossingRoutes (I := Fin N) G (StrictRoutePair N) := {
    cluster := fun i => C (idx i)
    center := fun i => centers (idx i)
    center_mem := fun i => center_mem (idx i)
    clusters_disjoint := fun {i j _} hu hv => idx_inj i j (cl_disj hu hv)
    source := routePairSource
    target := routePairTarget
    left := fun e => (path e).left
    right := fun e => (path e).right
    leftSpoke := fun e => Classical.choose (lc e)
    rightSpoke := fun e => Classical.choose (rc e)
    leftWithin := fun e => (Classical.choose_spec (lc e)).2
    rightWithin := fun e => (Classical.choose_spec (rc e)).2
    walk := fun e => (path e).walk
    disjoint := by
      intro a b v hva hvb
      have h := F.disjoint (path_mem a) (path_mem b) hva hvb
      rw [path_label,path_label] at h
      have h₁ := congrArg routePairSource h
      have h₂ := congrArg routePairTarget h
      apply Subtype.ext
      exact Prod.ext (idx_inj _ _ h₁) (idx_inj _ _ h₂)
    covers := by
      intro i j hij
      by_cases hlt : i < j
      · exact ⟨⟨(i,j),hlt⟩,Or.inl ⟨rfl,rfl⟩⟩
      · have hgt : j < i := by omega
        exact ⟨⟨(j,i),hgt⟩,Or.inr ⟨rfl,rfl⟩⟩
  }
  let inds := List.finRange N
  let pairs := strictRoutePairs N
  let vs := X.supportVertices inds pairs
  have hL (e : StrictRoutePair N) : (X.leftSpoke e).length ≤ r := (Classical.choose_spec (lc e)).1
  have hR (e : StrictRoutePair N) : (X.rightSpoke e).length ≤ r := (Classical.choose_spec (rc e)).1
  have hW (e : StrictRoutePair N) : (X.walk e).length ≤ r+r := (path e).short
  have hcounts : 4*w < inds.length := by simpa [inds,N] using enough
  obtain ⟨hsize,hno⟩ := X.smallWidthSupport inds pairs (List.nodup_finRange N)
    List.mem_finRange mem_strictRoutePairs hcounts hL hR hW
  have vs_in : ∀ v ∈ vs, v ∈ host := X.supportWithin inds pairs
    (fun i => cluster_active _ _ (center_mem (idx i)))
    (fun e v hv => cluster_active _ _ (X.leftWithin e v hv))
    (fun e v hv => cluster_active _ _ (X.rightWithin e v hv))
    (fun e => (path e).active_walk)
  let Y := selectVertices (fun v => v ∈ vs) host
  have Yn : Y.Sublist host := selectVertices_sublist _ _
  have Ysize := (Yn.nodup hhost).length_le_of_subset
    (fun v hv => (mem_selectVertices.mp hv).2)
  refine ⟨Y,Yn,?_ ,?_⟩
  · refine Nat.le_trans Ysize (Nat.le_trans hsize ?_)
    simp only [inds, List.length_finRange, show 2*r+(r+r)+1 = 4*r+1 by omega]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (4*r+1) (strictRoutePairs_length N)) N
  · rintro ⟨d⟩
    exact hno ⟨d.restrict (fun {_} hv => mem_selectVertices.mpr ⟨vs_in _ hv,hv⟩)⟩

/-- Finish the large case in §2. The input is a family of disjoint
small-radius clusters and a lower bound on each ball after deleting
at most the route-budget number of vertices. -/
theorem small_width_of_clusters {V : Type} {G : Graph V}
    {host : List V} {w r ℓ a : Nat} (C : Fin ℓ → Region V)
    (hhost : host.Nodup)
    (centers : Fin ℓ → V) (center_mem : ∀ i, C i (centers i))
    (cluster_active : ∀ i v, C i v → v ∈ host)
    (cl_disj : ∀ {i j v}, C i v → C j v → i = j)
    (spokes : ∀ i v, C i v → ∃ p : RouteWalk G (centers i) v, p.length ≤ r ∧ p.Within (C i))
    (survive : ∀ D : List V, D.length ≤ ℓ*ℓ*(r+r+1) →
      ∀ i : Fin ℓ, a ≤ (ballList G host D (C i) r).length)
    (mass : host.length*(4*w) < ℓ*a) :
    ∃ Y : List V, Y.Sublist host ∧
      Y.length ≤ (4*w+1) + (4*w+1)*(4*w+1)*(4*r+1) ∧
      ¬Nonempty (TreeDecomposition G (fun v => v ∈ Y) w) := by
  obtain ⟨F,hused,hmax⟩ := Routing.greedy (G := G) (S := C)
    (src := routePairSource) (dst := routePairTarget) (q := r+r)
    (active := fun v => v ∈ host) (strictRoutePairs ℓ)
  let D := LabeledRoute.used F.routes
  have hbudget : D.length ≤ ℓ*ℓ*(r+r+1) :=
    Nat.le_trans hused (Nat.mul_le_mul_right _ (strictRoutePairs_length ℓ))
  let B (i : Fin ℓ) : Region V :=
    routeBall G (fun v => v ∈ host ∧ v ∉ D) (C i) r
  have hBall (i : Fin ℓ) (_ : i ∈ List.finRange ℓ) :
      a ≤ (selectVertices (B i) host).length := survive D hbudget i
  obtain ⟨x,_,hx⟩ := shared_incidence host (List.finRange ℓ) B hBall
    (by simpa using mass)
  let pool := selectVertices (fun i => B i x) (List.finRange ℓ)
  let is := pool.take (4*w+1)
  have hsubP : pool.Sublist (List.finRange ℓ) := selectVertices_sublist _ _
  have hsubI : is.Sublist pool := List.take_sublist ..
  have hlen : is.length = 4*w+1 := by
    change (pool.take (4*w+1)).length = 4*w+1
    rw [List.length_take, Nat.min_eq_left (by change 4*w+1 ≤ pool.length; exact hx)]
  have hFin : (List.finRange ℓ).Pairwise (fun i j : Fin ℓ => i < j) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h
    simpa using h
  have hsorted := hFin.sublist (hsubI.trans hsubP)
  obtain ⟨Y,hY,hYsize,hYno⟩ := F.crossing_width_of_shared_point (w := w) hhost
    (fun e => hmax e (mem_strictRoutePairs e)) centers center_mem cluster_active cl_disj spokes
    is hsorted (by omega) x (fun i hi => (mem_selectVertices.mp (hsubI.subset hi)).2)
  exact ⟨Y,hY,by simpa only [hlen] using hYsize,hYno⟩

end ErdosPosa
