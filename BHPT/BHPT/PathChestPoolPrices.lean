module
public import BHPT.PathChestProjectionPools
public import BHPT.PathChestProbeNeighbors

@[expose] public section

/-! Stage E pricing at all genuine prefixes. Only free positions are
queried: the old endpoint pools are singletons. Every physical centre
is in a job pool, so an isolated deleted host is not inadvertently
included in the common-neighbour requirements. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins PathEnumeration Wire

variable {u v g : Nat}

theorem frozen_exposure_size (F : Graph u) (a : Fin u)
    (P : List (Fin u × Fin v)) (nd : (P.map Prod.fst).Nodup)
    (fresh : a∉P.map Prod.fst) :
    (exposed F [a] (P.map Prod.fst)).length = (frozenCenters F P a).length := by
  let Q := P.map Prod.fst
  let Z := exposed F [a] Q
  have sub (e : Edge u) (he : e∈Z) :
      (a=e.low ∧ e.high∈Q) ∨ (a=e.high ∧ e.low∈Q) := by
    have c := (List.mem_filter.mp he).2
    simp only [ended,List.singleton_append,List.mem_cons,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not] at c
    have ne := e.low_ne_high; grind only
  have all : Z.filter (Graph.incident a)=Z := by
    apply List.filter_eq_self.mpr
    intro e he
    exact decide_eq_true ((sub e he).imp And.left And.left)
  have n := other_nd a Z (F.nodup.filter _)
  have agree : (others a Z).Perm (Q.filter (AdjBit F a)) := by
    apply (List.perm_ext_iff_of_nodup n (nd.filter _)).mpr
    intro y
    rw [other_mem,List.mem_filter,adjBit_true]
    constructor
    · rintro ⟨e,m,h⟩
      have s := sub e m
      exact ⟨by have ne := e.low_ne_high; grind only,⟨e,(List.mem_filter.mp m).1,h⟩⟩
    · rintro ⟨m,e,he,r⟩
      refine ⟨e,List.mem_filter.mpr ⟨he,?_⟩,r⟩
      simp only [ended,List.singleton_append,List.mem_cons,Bool.and_eq_true,
        Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
      change a∉Q at fresh
      grind only
  have r := agree.length_eq
  rw [others_length,edgeIncidence,all] at r
  simpa only [Q,Z,List.filter_map,List.length_map,frozenCenters,Function.comp_def] using r

theorem prod_constant {α : Type} (A : List α) (w : Rat) :
    (A.map fun _ => w).prod=w^A.length := by
  induction A with
  | nil => simp
  | cons x A ih => simp only [List.map_cons,List.prod_cons,List.length_cons,Rat.pow_succ,ih,Rat.mul_comm w]

theorem common_model (F : Graph u) (w d : Rat) (A R : List (Fin u)) :
    model (price F (fun _ => w) (fun _ => d)) A R =
      w^A.length*d^(exposed F A R).length := by
  rw [model_edges,prod_constant,prod_constant]

variable {G : Graph v} (C : Piece G g 6)

def covered (Y : List (Fin v)) : Prop := ∀ y∈Y,∃ i,y∈C.pool i

/-- Uniform scales are allowed: side-density and guest-mask discrepancies
can be included in the two factors. The 8-unit allowance pays every
previously installed label, including both old endpoints. -/
structure PoolWindow (w d l h : Rat) : Prop where
  w0 : 0<w
  d0 : 0<d
  l0 : 0<l
  h0 : 0<h
  pools : ∀ (i : Fin 6) (Y : List (Fin v)), Y.Nodup → Y.length≤2 → covered C Y →
    l*(w*d^Y.length)+8≤((common G (C.pool (Piece.inside i)) Y).length:Rat) ∧
    ((common G (C.pool (Piece.inside i)) Y).length:Rat)≤h*(w*d^Y.length)

variable {w d l h : Rat}

theorem price_prefix (H : PoolWindow C w d l h)
    (T : Schedule (PathMenu.line 7) G C.pool)
    (free : T.next⊆(C.schedule (by decide)).next) :
    T.Pricing (fun _ => w) (fun _ => d) l h := by
  let F := PathMenu.line 7
  let ok (A : List (Fin 8)) (P : List (Fin 8 × Fin v)) :=
    Good F G C.pool P ∧ (A++P.map Prod.fst).Nodup ∧ A⊆(C.schedule (by decide)).next
  refine ⟨?_,Rat.le_of_lt H.l0,Rat.le_of_lt H.h0,⟨ok,⟨T.legal,T.positions,free⟩,?_,?_⟩⟩
  · intro a P
    rw [price,prod_constant]
    exact Rat.le_of_lt (Rat.mul_pos H.w0 (Rat.pow_pos H.d0))
  · intro a A P x z zx
    have n := List.nodup_cons.mp x.2.1
    exact ⟨x.1.grow F G C.pool a (fun j => n.1 (List.mem_append_right _ j)) z zx,
      (List.perm_middle (a:=a) (l₁:=A) (l₂:=P.map Prod.fst)).nodup_iff.mpr x.2.1,
      fun i m => x.2.2 (List.mem_cons_of_mem _ m)⟩
  · intro a A P x
    have n := List.nodup_cons.mp x.2.1
    have fresh : a∉P.map Prod.fst := fun m => n.1 (List.mem_append_right _ m)
    have z := x.2.2 (List.mem_cons_self (a:=a) (l:=A))
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
    let a := Piece.inside i
    let Y := frozenCenters F P a
    have len : Y.length≤2 := by
      simpa only [Y,frozenCenters,List.length_map,List.filter_map,Function.comp_def] using
        PathMenu.at_most_two a (P.map Prod.fst) x.1.uniqueSource
    have incl : covered C Y := by
      intro y hy
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp hy
      exact ⟨e.1,x.1.eligible e (List.mem_filter.mp m).1⟩
    have r := H.pools i Y (centers_nodup a P x.1) len incl
    have f := frozen_exposure_size F a P x.1.uniqueSource fresh
    have t := legalChoices_bounds F G C.pool C.pool_distinct a P
    have hi := Rat.natCast_le_natCast.mpr t.1
    have lo := Rat.natCast_le_natCast.mpr t.2
    rw [Rat.natCast_add] at lo
    have span := Rat.natCast_le_natCast.mpr (show P.length≤8 from prefix_length P x.1.uniqueSource)
    rw [Rat.natCast_ofNat] at span
    rw [price,prod_constant,f]
    change l*(w*d^Y.length)≤((legalChoices F G C.pool a P).length:Rat) ∧
      ((legalChoices F G C.pool a P).length:Rat)≤h*(w*d^Y.length)
    exact ⟨by have := r.1; grind only, Rat.le_trans hi r.2⟩


/-- The absolute denominator, with its actual six free factors and
seven graph factors, is positive independently of a choice of role. -/
theorem table_band (H : PoolWindow C w d l h) :
    l^6*(w^6*d^7) ≤ (((C.schedule (by decide)).table.length):Rat) ∧
    (((C.schedule (by decide)).table.length):Rat) ≤ h^6*(w^6*d^7) := by
  let T := C.schedule (by decide)
  have e : T.next.length=6 := by simp only [T,Piece.schedule,List.length_map,List.length_finRange]
  have f : (exposed (PathMenu.line 7) T.next (T.fixed.map Prod.fst)).length=7 := by
    change (exposed (PathMenu.line 7) ((List.finRange 6).map Piece.inside) [0,Fin.last 7]).length=7
    decide
  have k := (price_prefix C H T (fun _ m => m)).estimate
  rwa [common_model,e,f] at k

theorem table_nonempty (H : PoolWindow C w d l h) :
    0 < (C.actualCandidates (by decide)).length := by
  rw [C.actualCandidates_length]
  apply Rat.natCast_pos.mp
  have m := (table_band C H).1
  have t : 0<l^6*(w^6*d^7) :=
    Rat.mul_pos (Rat.pow_pos H.l0) (Rat.mul_pos (Rat.pow_pos H.w0) (Rat.pow_pos H.d0))
  grind only

def lockPrice (w d l h : Rat) (n r : Nat) := l^(6-n)/(h^6*(w^n*d^r))

def fitsLock (L : List (Fin 8 × Fin v)) (site : Fin 8 → Fin v) :=
  L.all fun i => decide (site i.1=i.2)

noncomputable def lockMass (L : List (Fin 8 × Fin v)) :=
  (C.schedule (by decide)).uniform (fun E => fitsLock L E.toFun)

def freeRank (L : List (Fin 8 × Fin v)) :=
  (exposed (PathMenu.line 7) (L.map Prod.fst) [0,Fin.last 7]).length

theorem lock_band (H : PoolWindow C w d l h)
    (L : List (Fin 8 × Fin v)) (owns : L.map Prod.fst⊆(C.schedule (by decide)).next)
    (legal : Good (PathMenu.line 7) G C.pool (L++C.outerSites)) :
    lockPrice w d l h L.length (freeRank L) ≤ lockMass C L ∧
    lockMass C L ≤ lockPrice w d h l L.length (freeRank L) := by
  let T := C.schedule (by decide)
  let U := T.freeze L owns legal
  have e : T.next.length=6 := by simp only [T,Piece.schedule,List.length_map,List.length_finRange]
  have f : U.next.length=6-L.length := by
    have t := (T.freeze_reorder L owns legal).length_eq
    rw [List.length_append,List.length_map,e] at t
    change 6=U.next.length+L.length at t
    omega
  have A := price_prefix C H T (fun _ m => m)
  have B := price_prefix C H U (fun _ m => (Hall.mem_without.mp m).1)
  have pos (W : Schedule (PathMenu.line 7) G C.pool) :
      0 < model (price (PathMenu.line 7) (fun _ => w) (fun _ => d)) W.next (W.fixed.map Prod.fst) := by
    rw [common_model]
    exact Rat.mul_pos (Rat.pow_pos H.w0) (Rat.pow_pos H.d0)
  have m := T.uniform_frozen_price L owns legal C.pool_distinct
    (fun _ => w) (fun _ => d) l h H.l0 H.h0 A B
    (Rat.mul_pos (Rat.pow_pos H.l0) (pos T)) (pos U)
    (by rw [prod_constant,prod_constant]; exact Rat.mul_pos (Rat.pow_pos H.w0) (Rat.pow_pos H.d0))
  dsimp only at m
  rw [prod_constant,prod_constant,e,f] at m
  exact m

section OnRead
variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  {G₀ : Graph (hostOrder b)} {n : Nat} {S : Fin n→AtomTemplate (hostOrder b) m}

/-- On the *same* D outcome, central pre-D scores suffice for every
orientation of every role. Restriction to covered labels means the
pool comparison need not hold for the isolated odd label. -/
theorem pool_window_read
    (P : PaidOrdinaryAtoms S) {q : BulkSite (hostOrder b) m n→Rat} {Δ : Rat}
    (post : G=GraphRemainder G₀ (P.choices.flatMap AtomChoice.edges))
    (read : ∀ a s (Y : List (Fin (hostOrder b))), Y.Nodup → Y.length≤2 →
      Read (menu S G₀ (roleGate E.free E.side a s) Y) P q Δ)
    (w0 : 0<w) (d0 : 0<d) (l0 : 0<l) (h0 : 0<h)
    (target : ∀ a (i : Fin 6) (Y : List (Fin (hostOrder b))),
      Y.Nodup → Y.length≤2 → covered (E.roster.job a) Y →
      let f := (menu S G₀ (roleGate E.free E.side (E.origin a).1
        ((E.word a).bit (Piece.inside i))) Y).score q
      l*(w*d^Y.length)+8+Δ*(hostOrder b:Rat)≤f ∧
      f+Δ*(hostOrder b:Rat)≤h*(w*d^Y.length)) :
    ∀ a,PoolWindow (E.roster.job a) w d l h := by
  intro a
  refine ⟨w0,d0,l0,h0,?_⟩
  intro i Y nd sz c
  obtain ⟨a₁,a₂⟩ := projected_pool_read E P post a i Y (read _ _ Y nd sz)
  obtain ⟨m₁,m₂⟩ := target a i Y nd sz c
  have step (x y a b e : Rat) (h₁ : -e ≤ x-y) (h₂ : x-y ≤ e)
      (h₃ : a+e≤y) (h₄ : y+e≤b) : a≤x ∧ x≤b := by grind only
  exact step _ _ _ _ _ a₁ a₂ m₁ m₂

end OnRead
end BHPT.PathCase.StageG
