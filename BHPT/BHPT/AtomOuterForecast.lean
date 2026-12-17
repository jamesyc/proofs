module
public import BHPT.AtomActualCones
public import BHPT.AtomColorComposed

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {v g c : Nat}

abbrev NativePort (v g : Nat) := Port (Edge.complete v).length (slotTable g v).length
abbrev NativeBank (v g : Nat) := PinBank (Edge.complete v).length (slotTable g v).length

def literalPort : NativePort v g→TerminalMoments.Address v g
  | .inl j => .inl (Edge.complete v)[j.val]
  | .inr j => .inr (slotTable g v)[j.val]

theorem index_lookup [DecidableEq α] (L : List α) (a : α) (mem : a∈L) :
    L[(indexIn L a mem).val]=a :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)

theorem literal_left (a : PinName v g) :
    literalPort (left (pinLine a))=.inl a.edge :=
  congrArg Sum.inl (index_lookup (Edge.complete v) a.edge (Edge.mem_complete a.edge))

theorem literal_right (a : PinName v g) :
    literalPort (right (pinLine a))=.inr (a.guest,a.tip) :=
  congrArg Sum.inr (index_lookup (slotTable g v) (a.guest,a.tip) (slot_in_table a.guest a.tip))

def NativeBank.named (B : NativeBank v g) (home : Fin g→Fin v→Prop) : Prop :=
  ∀ e∈B.lines,∃ p : PinName v g, e=pinLine p ∧ home p.guest p.host

def nativeForecastNeighborhood (B : NativeBank v g) (u : NativePort v g) :
    List (NativePort v g) :=
  u::forecastReads B.lines (fun e => decide (touch u e))

/-- Every source protection bit of the native slot or edge forecast
lies near that same literal unordered name pair. This still holds
for an empty port bank: its own protection bit is retained. -/
theorem native_forecast_proxy (B : NativeBank v g) (home : Fin g→Fin v→Prop)
    (names : B.named home) (u p : NativePort v g) (read : p∈nativeForecastNeighborhood B u) :
    PairWithin (hubIncidence home) 2 (atomPair (literalPort u)) (atomPair (literalPort p)) := by
  rcases List.mem_cons.mp read with eq|read
  · subst p
    exact pair_self _ _ _
  · obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp read
    obtain ⟨hB,eUse⟩ := List.mem_filter.mp he
    obtain ⟨a,rfl,h⟩ := names e hB
    have leftUsed : a.uses (literalPort (left (pinLine a)))=true :=
      literal_left a ▸ decide_eq_true rfl
    have rightUsed : a.uses (literalPort (right (pinLine a)))=true :=
      literal_right a ▸ decide_eq_true (show a.guest=a.guest ∧ a.tip=a.tip from ⟨rfl,rfl⟩)
    have useU : a.uses (literalPort u)=true := by
      have d : touch u (pinLine a) := of_decide_eq_true eUse
      rcases d with rfl|rfl
      · exact leftUsed
      · exact rightUsed
    have useP : a.uses (literalPort p)=true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl
      · exact leftUsed
      · exact rightUsed
    exact pair_join (pair_reverse (hub_incidence_symm home)
      (port_proxy_near home a h _ useU)) (port_proxy_near home a h _ useP)

theorem native_forecast_separate (B : NativeBank v g) (home : Fin g→Fin v→Prop)
    (names : B.named home) (u v : NativePort v g)
    (far : ¬PairWithin (hubIncidence home) 4 (atomPair (literalPort u)) (atomPair (literalPort v))) :
    ∀ t∈nativeForecastNeighborhood B v,t∉nativeForecastNeighborhood B u := by
  intro t b a
  exact far (pair_join (native_forecast_proxy B home names u t a)
    (pair_reverse (hub_incidence_symm home) (native_forecast_proxy B home names v t b)))

/-- The conditional color forecast obtained from the actual local
occupancy forecast and the forced treatment of the original
protection bit on this port. -/
def nativeColorForecast (B : NativeBank v g) (n : Nat) (u : NativePort v g)
    (S : ColorStock c) (a : Fin c) (keep : NativePort v g→Bool) : Rat :=
  indicator (decide (a=S.terminal))*indicator (!(keep u))+
    S.onOrdinary a*(1-B.forecast n (fun e => decide (touch u e)) keep-indicator (!(keep u)))

theorem native_color_forecast_reads (B : NativeBank v g) (n : Nat) (u : NativePort v g)
    (S : ColorStock c) (a : Fin c) :
    Reads (nativeForecastNeighborhood B u) (nativeColorForecast B n u S a) := by
  intro ω σ eq
  have h := eq u (List.mem_cons_self ..)
  have f := forecast_reads B.lines (2^n) (fun e => B.scale*B.mass e)
    (fun e => decide (touch u e)) ω σ (fun p hp => eq p (List.mem_cons_of_mem _ hp))
  change B.forecast n (fun e => decide (touch u e)) ω=B.forecast n (fun e => decide (touch u e)) σ at f
  unfold nativeColorForecast
  rw [h,f]

def nativeForecastTerm (B : NativeBank v g) (n : Nat) (S : NativePort v g→ColorStock c)
    (r : NativePort v g×Fin c) : ReadTerm (NativePort v g) where
  addresses := nativeForecastNeighborhood B r.1
  eval := nativeColorForecast B n r.1 (S r.1) r.2
  reads := native_color_forecast_reads B n r.1 (S r.1) r.2

/-- Outer protection averaging for the actual port formulas. This
is separate from the conditional-merge product in AtomActualCones,
so global dependence of the initial coloring never enters here. -/
theorem outer_native_color_product (B : NativeBank v g) (home : Fin g→Fin v→Prop)
    (names : B.named home) (n : Nat) (U : List (NativePort v g)) (nd : U.Nodup)
    (p : NativePort v g→Rat) (S : NativePort v g→ColorStock c)
    (R : List (NativePort v g×Fin c))
    (covered : ∀ r∈R,nativeForecastNeighborhood B r.1⊆U)
    (far : R.Pairwise fun a b => ¬PairWithin (hubIncidence home) 4
      (atomPair (literalPort a.1)) (atomPair (literalPort b.1))) :
    expectation p U (productValue (R.map (nativeForecastTerm B n S))) =
      ((R.map (nativeForecastTerm B n S)).map (fun t => expectation p U t.eval)).prod := by
  apply disjoint_product_many _ _ nd
  · intro x hx
    obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact covered r hr hx
  · exact List.pairwise_map.mpr (far.imp (fun {a b} h => native_forecast_separate B home names a.1 b.1 h))

end BHPT.AtomPrep.PinMerge
