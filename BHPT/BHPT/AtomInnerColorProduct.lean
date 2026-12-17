module
public import BHPT.AtomOuterForecast

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {v g c : Nat}

theorem NativeBank.colored_source (B : NativeBank v g) (n : Nat) (keep : NativePort v g→Bool)
    (k : Fin (B.prepared n keep).colored.length) :
    (B.prepared n keep).colored[k.val].1∈B.lines := by
  let P := B.prepared n keep
  have h : P.colored[k.val].1∈P.colored.map Prod.fst :=
    List.mem_map.mpr ⟨P.colored[k.val],List.getElem_mem _,rfl⟩
  rw [P.exact_copies] at h
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp h
  have q := (List.mem_replicate.mp hm).2
  exact q.symm ▸ he

noncomputable def NativeBank.fiberName (B : NativeBank v g) (h : Fin g→Fin v→Prop)
    (names : B.named h) (n : Nat) (keep : NativePort v g→Bool)
    (k : Fin (B.prepared n keep).colored.length) : PinName v g :=
  Classical.choose (names _ (B.colored_source n keep k))

theorem NativeBank.fiber_name_line (B : NativeBank v g) (h : Fin g→Fin v→Prop)
    (names : B.named h) (n : Nat) (keep : NativePort v g→Bool)
    (k : Fin (B.prepared n keep).colored.length) :
    (B.prepared n keep).colored[k.val].1=pinLine (B.fiberName h names n keep k) :=
  (Classical.choose_spec (names _ (B.colored_source n keep k))).1

theorem NativeBank.fiber_name_home (B : NativeBank v g) (h : Fin g→Fin v→Prop)
    (names : B.named h) (n : Nat) (keep : NativePort v g→Bool)
    (k : Fin (B.prepared n keep).colored.length) :
    h (B.fiberName h names n keep k).guest (B.fiberName h names n keep k).host :=
  (Classical.choose_spec (names _ (B.colored_source n keep k))).2

noncomputable def NativeBank.fiberProjection (B : NativeBank v g) (h : Fin g→Fin v→Prop)
    (names : B.named h) (n : Nat) (keep : NativePort v g→Bool) :
    PinProjection (fun k : Fin (B.prepared n keep).colored.length => (B.prepared n keep).colored[k.val].1) v g where
  token := B.fiberName h names n keep
  incidence := hubIncidence h
  symmetric := hub_incidence_symm h
  pin_incidence := B.fiber_name_home h names n keep
  physical_exact {x y} e := by
    rw [B.fiber_name_line h names n keep x,B.fiber_name_line h names n keep y] at e
    exact (actualProjection (B.fiberName h names n keep) h (B.fiber_name_home h names n keep)).physical_exact e
  slot_exact {x y} e := by
    rw [B.fiber_name_line h names n keep x,B.fiber_name_line h names n keep y] at e
    exact (actualProjection (B.fiberName h names n keep) h (B.fiber_name_home h names n keep)).slot_exact e

theorem NativeBank.fiber_port_proxy (B : NativeBank v g) (h : Fin g→Fin v→Prop)
    (names : B.named h) (n : Nat) (keep : NativePort v g→Bool) (u : NativePort v g)
    (k : Fin (B.prepared n keep).colored.length)
    (t : touch u (B.prepared n keep).colored[k.val].1) :
    PairWithin (hubIncidence h) 1 (B.fiberName h names n keep k).pair (atomPair (literalPort u)) := by
  let p := B.fiberName h names n keep k
  rw [B.fiber_name_line h names n keep k] at t
  apply port_proxy_near h p (B.fiber_name_home h names n keep k)
  rcases t with rfl|rfl
  · rw [literal_left]
    exact decide_eq_true rfl
  · rw [literal_right]
    exact decide_eq_true ⟨rfl,rfl⟩

noncomputable def NativeBank.fiberColorRead (B : NativeBank v g) (n d : Nat)
    (keep : NativePort v g→Bool) (u : NativePort v g) (S : ColorStock c) (a : Fin c) :
    ReadTerm (PlanAddress (B.prepared n keep).colored.length) := by
  let P := B.prepared n keep
  let lines : Fin P.colored.length→Line (Edge.complete v).length (slotTable g v).length :=
    fun k => P.colored[k.val].1
  let T := markCopies lines (fun e => decide (touch u e))
  refine ⟨groupReadSet lines n d T,fun w => S.byState (B.portState n d keep u w) (some a),?_⟩
  intro ω σ same
  have e := group_reads P.plan d T ω σ same
  have pv : (B.portState n d keep u ω).vacant=(B.portState n d keep u σ).vacant :=
    congrArg Bool.not (indicator_eq_imp e)
  change S.byState (B.portState n d keep u ω) (some a)=S.byState (B.portState n d keep u σ) (some a)
  unfold ColorStock.byState
  rw [pv]
  rfl

theorem NativeBank.fiber_color_separate (B : NativeBank v g) (h : Fin g→Fin v→Prop)
    (names : B.named h) (n d : Nat) (keep : NativePort v g→Bool)
    (S : NativePort v g→ColorStock c) (u w : NativePort v g×Fin c)
    (far : ¬PairWithin (hubIncidence h) (4*(n*(d+1))+2) (atomPair (literalPort u.1)) (atomPair (literalPort w.1))) :
    ∀ t∈(B.fiberColorRead n d keep w.1 (S w.1) w.2).addresses,
      t∉(B.fiberColorRead n d keep u.1 (S u.1) u.2).addresses := by
  let Q := B.fiberProjection h names n keep
  let P := B.prepared n keep
  let lines : Fin P.colored.length→Line (Edge.complete v).length (slotTable g v).length := fun k => P.colored[k.val].1
  intro t tt ts
  change t∈groupReadSet lines n d (markCopies lines (fun e => decide (touch u.1 e))) at ts
  change t∈groupReadSet lines n d (markCopies lines (fun e => decide (touch w.1 e))) at tt
  obtain ⟨x,hx,xr⟩ := List.mem_flatMap.mp ts
  obtain ⟨y,hy,yr⟩ := List.mem_flatMap.mp tt
  have v := Q.read_cone (plan_read_mem.mp xr).2
  have z := pair_reverse Q.symmetric (Q.read_cone (plan_read_mem.mp yr).2)
  have uNear := pair_reverse Q.symmetric (B.fiber_port_proxy h names n keep u.1 x
    (of_decide_eq_true (List.mem_filter.mp hx).2))
  have wNear := B.fiber_port_proxy h names n keep w.1 y (of_decide_eq_true (List.mem_filter.mp hy).2)
  have eq : 1+(2*(n*(d+1))+2*(n*(d+1)))+1=4*(n*(d+1))+2 := by omega
  exact far (eq ▸ pair_join (pair_join uNear (pair_join v z)) wNear)

/-- Actual conditional colored-tag moments after all randomized
matching layers, with the correct independent categorical kernels
integrated at the end of each disjoint port read. -/
theorem inner_native_color_product (B : NativeBank v g) (h : Fin g→Fin v→Prop)
    (names : B.named h) (n d : Nat) (s : Rat) (keep : NativePort v g→Bool)
    (S : NativePort v g→ColorStock c) (R : List (NativePort v g×Fin c))
    (far : R.Pairwise fun u w => ¬PairWithin (hubIncidence h) (4*(n*(d+1))+2)
      (atomPair (literalPort u.1)) (atomPair (literalPort w.1))) :
    expectation (planProb s) (planAddresses (B.prepared n keep).colored.length n)
      (productValue (R.map (fun u => B.fiberColorRead n d keep u.1 (S u.1) u.2))) =
      (R.map (fun u => B.conditionalColor n d s keep u.1 (S u.1) u.2)).prod := by
  have e := disjoint_product_many (planProb s) (planAddresses (B.prepared n keep).colored.length n)
    (plan_addresses_nodup _ _)
    (R.map fun u => B.fiberColorRead n d keep u.1 (S u.1) u.2)
    (by
      intro p hp
      obtain ⟨t,ht,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      let P := B.prepared n keep
      let lines : Fin P.colored.length→Line (Edge.complete v).length (slotTable g v).length := fun k => P.colored[k.val].1
      change p∈groupReadSet lines n d (markCopies lines (fun e => decide (touch u.1 e))) at hp
      exact group_read_sub hp)
    (List.pairwise_map.mpr (far.imp (fun {u w} f => B.fiber_color_separate h names n d keep S u w f)))
  rw [e,List.map_map]
  simp only [NativeBank.fiberColorRead,PinBank.conditionalColor,Function.comp_def]

end BHPT.AtomPrep.PinMerge
