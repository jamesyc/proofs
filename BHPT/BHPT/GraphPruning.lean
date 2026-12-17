module
public import BHPT.ForestPruning

@[expose] public section

namespace BHPT.AtomPrep

open ForestRoutes
variable {v : Nat}

noncomputable def graphRoute (G : Graph v) (r x : Fin v) : List (Fin v) := by
  classical
  exact if h : Nonempty (G.Path r x) then r::(Classical.choice h).tail else [x]

theorem graph_route_eq (G : Graph v) (r x : Fin v) (acyc : G.acyclic) (p : G.Path r x) :
    graphRoute G r x=r::p.tail := by
  classical
  unfold graphRoute
  rw [dite_eq_left (show Nonempty (G.Path r x) from ⟨p⟩),acyc (Classical.choice ⟨p⟩) p]

noncomputable def graphRoutes (G : Graph v) (r : Fin v) (acyc : G.acyclic) :
    ForestRoutes (Fin v) where
  route := graphRoute G r
  endpoint x := by
    classical
    by_cases h : Nonempty (G.Path r x)
    · rw [graph_route_eq G r x acyc (Classical.choice h)]
      exact (Classical.choice h).endpoint
    · simp only [graphRoute,dite_eq_right h]
      rfl
  distinct x := by
    classical
    by_cases h : Nonempty (G.Path r x)
    · rw [graph_route_eq G r x acyc (Classical.choice h)]
      exact (Classical.choice h).distinct
    · simp [graphRoute,dite_eq_right h]
  ancestor x y hx := by
    classical
    by_cases h : Nonempty (G.Path r y)
    · let p := Classical.choice h
      rw [graph_route_eq G r y acyc p] at hx ⊢
      rcases List.mem_cons.mp hx with e|hx
      · rw [e,graph_route_eq G r r acyc (Graph.Path.nil r)]
        exact ⟨p.tail,rfl⟩
      · obtain ⟨A,B,hA⟩ := List.append_of_mem hx
        have eq : p.tail=(A++[x])++B := by simpa only [List.append_assoc,List.singleton_append] using hA
        have endA : (r::(A++[x])).getLast?=some x := by
          change ((r::A)++[x]).getLast?=some x
          rw [List.getLast?_append]
          rfl
        rw [graph_route_eq G r x acyc (p.initial _ B eq endA)]
        exact ⟨B,by change r::((A++[x])++B)=r::p.tail; rw [eq]⟩
    · have hy : graphRoute G r y=[y] := by simp only [graphRoute,dite_eq_right h]
      rw [hy] at hx
      rw [List.mem_singleton.mp hx]
      exact List.prefix_rfl

theorem graph_link_of_adj (G : Graph v) (r x y : Fin v) (acyc : G.acyclic)
    (hx : Nonempty (G.Path r x)) (hy : Nonempty (G.Path r y)) (h : G.Adj x y) :
    (graphRoutes G r acyc).Link x y := by
  let p := Classical.choice hx
  let q := Classical.choice hy
  change graphRoute G r y=graphRoute G r x++[y] ∨ graphRoute G r x=graphRoute G r y++[x]
  rw [graph_route_eq G r x acyc p,graph_route_eq G r y acyc q]
  rcases G.adjacent_root_paths acyc p q h with a|a
  · exact .inl (congrArg (r::·) a)
  · exact .inr (congrArg (r::·) a)

theorem prune_rooted_graph_component (G : Graph v) (r : Fin v) (a : G.acyclic)
    (U : List (Fin v)) (K : Nat) (reach : ∀ x∈U,Nonempty (G.Path r x))
    (inside : ∀ x∈U,∀ p : G.Path r x,∀ y∈r::p.tail,y∈U) :
    Nonempty ((graphRoutes G r a).Pruning U K) := by
  apply (graphRoutes G r a).pruning_exists K r U
  · intro x hx y hy
    let p := Classical.choice (reach x hx)
    change y∈graphRoute G r x at hy
    rw [graph_route_eq G r x a p] at hy
    exact inside x hx p y hy
  · intro x hx
    let p := Classical.choice (reach x hx)
    change r∈graphRoute G r x
    rw [graph_route_eq G r x a p]
    simp

theorem prune_tree (T : Tree) (K : Nat) (r : Fin T.order) :
    Nonempty ((graphRoutes T.graph r T.acyclic).Pruning (List.finRange T.order) K) :=
  prune_rooted_graph_component T.graph r T.acyclic (List.finRange T.order) K
    (fun x _ => T.connected r x) (fun _ _ _ y _ => List.mem_finRange y)

theorem pruning_block_walk (G : Graph v) (r : Fin v) (a : G.acyclic)
    {U : List (Fin v)} {K : Nat} (P : (graphRoutes G r a).Pruning U K)
    (reach : ∀ x∈U,Nonempty (G.Path r x)) {B : List (Fin v)} (b : B∈P.blocks)
    {x : Fin v} {L : List (Fin v)} (xb : x∈B) (walk : G.walk x L)
    (live : ∀ y∈L,y∈U ∧ y∉P.marks) : ∀ y∈L,y∈B := by
  induction L generalizing x with
  | nil => intro y hy; cases hy
  | cons z L ih =>
    have xx := P.live B b x xb
    have zz := live z (by simp)
    have e := graph_link_of_adj G r x z a (reach x xx.1) (reach z zz.1) walk.1
    obtain ⟨C,hC,xc,zc⟩ := P.edge x xx.1 z zz.1 xx.2 zz.2 e
    have eq := P.disjoint B b C hC x xb xc
    have zb : z∈B := eq ▸ zc
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact zb
    · exact ih zb walk.2 (fun t ht => live _ (List.mem_cons_of_mem _ ht)) y hy

end BHPT.AtomPrep
