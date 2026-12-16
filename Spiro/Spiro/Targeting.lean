module
public import Spiro.Uniform

/-!
# The targeted-signing induction

Only doubled integral targets are needed. The parity term records exact
rounding at a half-integer, while the certificate absorbs the squared miss.
-/
@[expose] public section
namespace Spiro
open SimpleGraph Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree)
  {u v : Fin n} {I S : Finset (Fin n)} {r : ℤ} {b : Bool}

/-- Unnormalized result for one target. -/
def Hit (b : Bool) (u : Fin n) (S : Finset (Fin n)) (r : ℤ) : Prop :=
  ∃ d x g m, Works h b u d S x g m ∧ (2*x-r)^2 - 2*g ≤ r % 2

/-- A full family of targets with the minority-side guarantee. -/
def Targets (b : Bool) (u : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ r : ℤ, 0 ≤ r → r ≤ 2*pop h b S →
    ∃ d x g m, Works h b u d S x g m ∧ (2*x-r)^2 - 2*g ≤ r % 2 ∧
      (r ≤ pop h b S → 2*x ≤ pop h b S)

def ChildTargets (b : Bool) (u : Fin n) (I : Finset (Fin n)) : Prop :=
  ∀ v ∈ I, Targets h b v (branch h u v)

theorem complete_targets (hh : ∀ r : ℤ, 0 ≤ r → r ≤ pop h b S → Hit h b u S r) :
    Targets h b u S := by
  intro r hr hr'
  by_cases hsmall : r ≤ pop h b S
  · obtain ⟨d,x,g,m,p,hx⟩ := hh r hr hsmall
    by_cases hs : 2*x ≤ pop h b S
    · exact ⟨d,x,g,m,p,hx,fun _ => hs⟩
    · have hf := Arith.sign_flip hsmall (show pop h b S ≤ 2*x by omega)
      exact ⟨-d,pop h b S-x,g,m,p.reverse,by omega,fun _ => by omega⟩
  · obtain ⟨d,x,g,m,p,hx⟩ := hh (2*pop h b S-r) (by omega) (by omega)
    have hi : (2*(pop h b S-x)-r)^2 = (2*x-(2*pop h b S-r))^2 := by ring
    exact ⟨-d,pop h b S-x,g,m,p.reverse,by omega,fun _ => by omega⟩

/-- Fill whole children until a single partially-filled child absorbs the
remaining request. The right-hand component always includes the hub. -/
theorem even_fill (hu : hue h u = !b) (hf : Fan G u I) (hh : ChildTargets h b u I)
    (hr : 0 ≤ r) (hr' : r ≤ 2*pop h b (crown h u I)) :
    ∃ x g m, Works h b u 0 (crown h u I) x g m ∧ (2*x-r)^2 - 2*g ≤ r%2 := by
  induction I using Finset.induction_on generalizing r with
  | empty =>
    have p := uniform_even h hu hf
    rw [crown_empty, pop_exclude h hu] at hr'
    have he : r = 0 := by omega
    exact ⟨0,0,0,p,by rw [he]; decide⟩
  | @insert v I hv ih =>
    have ha := hf v (mem_insert_self _ _)
    have hg := hf.sub (subset_insert v I)
    rw [crown_pop h b ha hg hv] at hr'
    by_cases hc : r ≤ 2*count h b u v
    · obtain ⟨d,x,g,m,hp,hx,_⟩ := hh v (mem_insert_self _ _) r hr hc
      have ha' := attach h ha (show Fits h b u 0 from Or.inr ⟨hu,rfl⟩) hp
      have hj := join_even h ha hg hv ha' (uniform_even h hu hg)
      simp only [add_zero] at hj
      exact ⟨x,g,m,hj,hx⟩
    · have htail : ChildTargets h b u I := fun w hw => hh w (mem_insert_of_mem hw)
      obtain ⟨x,g,m,hp,hx⟩ := ih hg htail (r := r-2*count h b u v)
        (by omega) (by omega)
      have hj := join_even h ha hg hv (mono_branch h hu ha).2 hp
      simp only [zero_add] at hj
      refine ⟨count h b u v + x,g,m,hj,?_⟩
      rw [show 2*(count h b u v+x)-r = 2*x-(r-2*count h b u v) by ring]
      omega

theorem odd_light_fill (hu : hue h u = b) (hf : Fan G u I)
    (hr : 0 ≤ r) (hr' : r ≤ pop h b (crown h u I))
    (hs : ∀ v ∈ I, 2*count h b u v ≤ 2*pop h b (crown h u I)-r) :
    Hit h b u (crown h u I) r := by
  by_cases h₀ : 2 ≤ 2*pop h b (crown h u I)-r
  · exact ⟨-1,0,_,0,odd_spread h hu hf,Arith.odd_light hr' hr (spread_bound h hu hf h₀ hs)⟩
  · have ha : r = 0 ∨ r = 1 := by omega
    exact ⟨-1,0,0,0,uniform_odd h hu hf,by rcases ha with rfl | rfl <;> decide⟩

theorem odd_heavy_fill (hu : hue h u = b) (hf : Fan G u I) (hh : ChildTargets h b u I)
    (hr' : r ≤ pop h b (crown h u I)) (hv : v ∈ I)
    (hs : 2*pop h b (crown h u I)-r < 2*count h b u v) :
    Hit h b u (crown h u I) r := by
  let J := I.erase v
  have ha := hf v hv
  have hg := hf.sub (erase_subset v I)
  have hn : v ∉ J := notMem_erase _ _
  have he : insert v J = I := insert_erase hv
  let t := pop h b (crown h u J)
  have ht : 0 ≤ t := pop_nonneg h _ _
  have hspl : pop h b (crown h u I) = count h b u v + t := by
    rw [← he, crown_pop h b ha hg hn]
  have hu' : r - 2*t ≤ count h b u v := by omega
  obtain ⟨d,x,g,m,hp,hx,hm⟩ := hh v hv (r-2*t) (by omega)
    (show r-2*t ≤ 2*count h b u v by omega)
  have ha' := attach h ha (show Fits h b u (-1) from Or.inl ⟨hu,Or.inr rfl⟩) hp
  have hj := join_negative h ha hg hn ha' (uniform_odd h hu hg) (hm hu')
  rw [he, add_zero] at hj
  exact ⟨-1,x,_,x,hj,Arith.heavy_gain hspl ht hr' (by exact le_rfl) hx⟩

theorem targeted (b : Bool) (u : Fin n) (I : Finset (Fin n)) (hf : Fan G u I) :
    Targets h b u (crown h u I) := by
  have hh : ChildTargets h b u I := by
    intro v hv
    have ha := hf v hv
    rw [branch_decomp h ha]
    exact targeted b v ((neighbors G v).erase u) (below_fan v u)
  apply complete_targets h
  intro r hr hr'
  by_cases hu : hue h u = b
  · by_cases hs : ∀ v ∈ I, 2*count h b u v ≤ 2*pop h b (crown h u I)-r
    · exact odd_light_fill h hu hf hr hr' hs
    · simp only [not_forall, not_le] at hs
      obtain ⟨v,hv,hv'⟩ := hs
      exact odd_heavy_fill h hu hf hh hr' hv hv'
  · obtain ⟨x,g,m,p,hx⟩ := even_fill h (Bool.eq_not_of_ne hu) hf hh hr (by omega)
    exact ⟨0,x,g,m,p,hx⟩
termination_by (crown h u I).card
decreasing_by exact crown_smaller h hf hv

theorem even_target (hu : hue h u = !b) (hf : Fan G u I)
    (hr : 0 ≤ r) (hr' : r ≤ 2*pop h b (crown h u I)) :
    ∃ x g m, Works h b u 0 (crown h u I) x g m ∧ (2*x-r)^2 - 2*g ≤ r%2 := by
  obtain ⟨d,x,g,m,p,hx,_⟩ := targeted h b u I hf r hr hr'
  have hd : d = 0 := by
    rcases p.fits (by simp [crown]) with ⟨hc,_⟩|⟨_,hd⟩
    · rw [hu] at hc; cases b <;> contradiction
    · exact hd
  subst d
  exact ⟨x,g,m,p,hx⟩

end Spiro
