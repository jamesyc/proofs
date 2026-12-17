module
public import BHPT.AtomDecompFroster

@[expose] public section

/-! Preserve the actual path images, not merely existential packability.
In particular a paid run consumes no edge of the parity roster. -/
namespace BHPT.AtomPrep.Parity
open Binary PathCase

namespace PathPayment

variable {m n : Nat} {F : Family m} {B : (i : Fin m)→BarePacking (F i)}
  {C : Plans B} {A : Exterior C n} (P : PaidCrops A)

theorem occurrence_cases {e : Leaf.Occurrence F} (h : e ∈ Leaf.occurrences F) :
    e ∈ exteriorOccurrences C ∨
      ∃ (a : Fin (C e.1).count) (t : Fin ((C e.1).kind a).length),
        ((C e.1).request a).edge t = e.2 := by
  by_cases p : e.2 ∈ (C e.1).removed
  · obtain ⟨a, ha⟩ := ((C e.1).mem_removed e.2).mp p
    obtain ⟨t, _, q⟩ := List.mem_map.mp ha
    exact .inr ⟨a,t,q⟩
  · exact .inl (List.mem_filter.mpr ⟨h, decide_eq_true p⟩)

theorem paid_distinct : (paidEdges F P.embedding).Nodup := by
  let get := fun e : Leaf.Occurrence F => Edge.map (P.embedding e.1) e.2
  have inj : ∀ {a b}, a ∈ Leaf.occurrences F → b ∈ Leaf.occurrences F →
      get a = get b → a=b := by
    intro a b ha hb eq
    rcases occurrence_cases (C := C) ha with ea | ⟨x,t,ea⟩ <;>
      rcases occurrence_cases (C := C) hb with eb | ⟨y,u,eb⟩
    · have vals := congrArg Subtype.val eq
      change (Edge.map (P.embedding a.1) a.2).val =
        (Edge.map (P.embedding b.1) b.2).val at vals
      rw [P.pays_exterior_name a ea, P.pays_exterior_name b eb] at vals
      exact eq_of_nodup_key _ _ A.originalEdgesDistinct ea eb vals
    · have r : get b = (P.runs b.1 y).edge u := by
        dsimp [get]
        rw [← eb, P.pays_requested_edge]
      have e : exteriorName A.image a = ((P.runs b.1 y).edge u).val :=
        (P.pays_exterior_name a ea).symm.trans (congrArg Subtype.val (eq.trans r))
      exact False.elim (A.unused a ea (e.symm ▸
        List.mem_map.mpr ⟨_, (P.runs b.1 y).edge_mem_graph u, rfl⟩))
    · have r : get a = (P.runs a.1 x).edge t := by
        dsimp [get]
        rw [← ea, P.pays_requested_edge]
      have e : exteriorName A.image b = ((P.runs a.1 x).edge t).val :=
        (P.pays_exterior_name b eb).symm.trans (congrArg Subtype.val (eq.symm.trans r))
      exact False.elim (A.unused b eb (e.symm ▸
        List.mem_map.mpr ⟨_, (P.runs a.1 x).edge_mem_graph t, rfl⟩))
    · have l : get a = (P.runs a.1 x).edge t := by
        dsimp [get]
        rw [← ea, P.pays_requested_edge]
      have r : get b = (P.runs b.1 y).edge u := by
        dsimp [get]
        rw [← eb, P.pays_requested_edge]
      let aa : CropAddress C := ⟨a.1,x⟩
      let bb : CropAddress C := ⟨b.1,y⟩
      have rr := l.symm.trans (eq.trans r)
      have i : a.1 = b.1 := by
        apply Classical.byContradiction
        intro ne
        exact P.separateEdges aa bb (fun h => ne (congrArg (fun w : CropAddress C => w.1) h)) t u rr
      rcases a with ⟨i₀,e⟩
      rcases b with ⟨i₁,f⟩
      change i₀=i₁ at i
      subst i₁
      change Edge.map (P.embedding i₀) e = Edge.map (P.embedding i₀) f at eq
      exact congrArg (fun e => Sigma.mk i₀ e) (Leaf.map_edge_inj (P.embedding i₀) eq)
  have nd := nodup_key_of_injective_on _ get (Leaf.occurrences_unique F) inj
  rw [Leaf.map_occurrences (P.embedding)] at nd

  exact nd

theorem lifted {a b : Leaf.Occurrence F} (ma : a∈Leaf.occurrences F)
    (mb : b∈Leaf.occurrences F)
    (eq : Edge.map (P.embedding a.1) a.2=Edge.map (P.embedding b.1) b.2) : a=b := by
  have nd := paid_distinct P
  rw [←Leaf.map_occurrences] at nd
  exact eq_of_nodup_key _ _ nd ma mb eq

end PathPayment

namespace Batch
open LeafRoster

variable {g n c d : Nat} {F : Family g} (W : Batch F)
  {B : (i : Fin g)→BarePacking (W.family i)} {C : Plans B}
  (A : Exterior C n) (V : W.Ports A)
  {pending : List (Fin (hostOrder n) × Fin (hostOrder n))}
  (R : BReceipt (L:=W.roster A V) (H:=A.residual) pending c d)

def after : Exterior C n where
  image := A.image
  injective := A.injective
  originalEdgesDistinct := A.originalEdgesDistinct
  residual := R.residual
  unused e m h := by
    obtain ⟨x,hx,xv⟩ := List.mem_map.mp h
    exact A.unused e m (List.mem_map.mpr
      ⟨x,R.exact.symm.subset (List.mem_append_left _ hx),xv⟩)

variable (P : PaidCrops (W.after A V R))

theorem disjoint {o : Leaf.Occurrence W.family} (m : o∈Leaf.occurrences W.family)
    {b} (h : b∈R.bills) : Edge.map (P.embedding o.1) o.2≠b.edge := by
  intro eq
  rcases PathPayment.occurrence_cases (C:=C) m with u|⟨a,t,eq'⟩
  · have val : b.edge.val=exteriorName A.image o :=
      (congrArg Subtype.val eq.symm).trans (P.pays_exterior_name o u)
    exact A.unused o u (List.mem_map.mpr ⟨b.edge,b.edge_mem,val⟩)
  · have nd := List.nodup_append.mp (R.exact.nodup_iff.mp A.residual.nodup)
    rw [←eq',P.pays_requested_edge] at eq
    exact nd.2.2 _ ((P.runs o.1 a).edge_mem_graph t) _ (List.mem_map.mpr ⟨b,h,rfl⟩) eq

def send (b : (W.roster A V).Bill A.residual) : Site (F:=F) := W.ids.get b.leaf

theorem sent (b : (W.roster A V).Bill A.residual) : W.send A V b∈W.ids :=
  W.ids.get_mem _

theorem one_bill {b a} (hb : b∈R.bills) (ha : a∈R.bills)
    (eq : W.send A V b=W.send A V a) : b=a :=
  eq_of_nodup_key _ _ R.paid.leaves hb ha (Decomp.get_inj W.ids_distinct eq)

theorem billed {s : Site (F:=F)} (m : s∈W.ids) : ∃ b∈R.bills,W.send A V b=s := by
  obtain ⟨k,e⟩ := List.mem_iff_get.mp m
  obtain ⟨b,hb,h⟩ := List.mem_map.mp (R.allLeaves.symm.subset (List.mem_finRange k))
  exact ⟨b,hb,(congrArg W.ids.get h).trans e⟩

noncomputable def value (s : Site (F:=F)) : Fin (hostOrder n) :=
  if h : s∈W.ids then (Classical.choose (W.billed A V R h)).head
  else P.place s.1 ((W.rows s.1).number s.2)

theorem billed_value {b} (m : b∈R.bills) : W.value A V R P (W.send A V b)=b.head := by
  rw [value,dite_eq_left (W.sent A V b)]
  have h := Classical.choose_spec (W.billed A V R (W.sent A V b))
  rw [W.one_bill A V R h.1 m h.2]

theorem rest_value (i : Fin g) (x : Fin (F i).order) (h : x∉(W.rows i).gone) :
    W.value A V R P ⟨i,x⟩=P.place i ((W.rows i).number x) :=
  dite_eq_right (fun a => h (W.mem_ids.mp a))

theorem bill_away (stay : W.Clear (C:=C)) {b} (_m : b∈R.bills)
    (i : Fin g) (x : Fin (F i).order) (h : x∉(W.rows i).gone)
    (e : (W.send A V b).1=i) : W.value A V R P ⟨i,x⟩≠b.head := by
  have hit : (W.send A V b).2∈(W.rows (W.send A V b).1).gone :=
    W.mem_ids.mp (W.sent A V b)
  have nempty : (W.rows i).gone≠[] := e ▸ List.ne_nil_of_mem hit
  have legal : V.ok i b.head=true := e ▸ (show V.ok (W.send A V b).1 b.head=true from b.allowed)
  rw [W.rest_value A V R P i x h,P.place_old (stay i nempty _)]
  exact V.unused i b.head legal _ (stay i nempty _)

theorem inject (stay : W.Clear (C:=C)) (i : Fin g) {x y : Fin (F i).order}
    (eq : W.value A V R P ⟨i,x⟩=W.value A V R P ⟨i,y⟩) : x=y := by
  by_cases hx : x∈(W.rows i).gone
  · obtain ⟨b,hb,u⟩ := W.billed A V R (W.mem_ids.mpr hx)
    rw [←u,W.billed_value A V R P hb] at eq
    by_cases hy : y∈(W.rows i).gone
    · obtain ⟨a,ha,w⟩ := W.billed A V R (W.mem_ids.mpr hy)
      rw [←w,W.billed_value A V R P ha] at eq
      have slot : b.slot = a.slot :=
        Prod.ext ((congrArg Sigma.fst u).trans (congrArg Sigma.fst w).symm) eq
      have same := eq_of_nodup_key _ _ R.paid.slots hb ha slot
      exact eq_of_heq (Sigma.mk.inj (u.symm.trans ((congrArg (W.send A V) same).trans w))).2
    · exact False.elim (W.bill_away A V R P stay hb i y hy (congrArg Sigma.fst u) eq.symm)
  · by_cases hy : y∈(W.rows i).gone
    · obtain ⟨a,ha,w⟩ := W.billed A V R (W.mem_ids.mpr hy)
      rw [←w,W.billed_value A V R P ha] at eq
      exact False.elim (W.bill_away A V R P stay ha i x hx (congrArg Sigma.fst w) eq)
    · rw [W.rest_value A V R P i x hx,W.rest_value A V R P i y hy] at eq
      have p := congrArg (W.rows i).get (P.place_inj i eq)
      rwa [(W.rows i).get_number x hx,(W.rows i).get_number y hy] at p

noncomputable def placement (stay : W.Clear (C:=C)) (i : Fin g) :
    Edge.Embedding (F i).order (hostOrder n) :=
  ⟨fun x => W.value A V R P ⟨i,x⟩,fun eq => W.inject A V R P stay i eq⟩

end Batch
end BHPT.AtomPrep.Parity
