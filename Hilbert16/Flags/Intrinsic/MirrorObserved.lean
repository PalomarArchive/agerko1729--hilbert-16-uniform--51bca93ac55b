module

public import Hilbert16.Flags.Intrinsic.RawSymmetry
public import Hilbert16.Flags.Variations.Views

@[expose] public section

/-! Conjugation also preserves tests sampled from the two
inputs of every linked transition. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  [l.NeBot] {D : Tree n (ι→ℂ) (n+1)} {J : Set (ι→ℂ)} {c : ℂ}
attribute [local irreducible] sampleBorder Moving.points

open Complex
open scoped ComplexConjugate
local notation "X" => Point n (ι→ℂ)
variable {M : ℝ} (hc : L.FreezeContext M y bg) {i k : Fin (n+1)}

omit [Fintype ι] in
lemma recoveredPlace_star (x : X) (hx : (x.1 0).im ≠ 0) :
    recoveredPlace (star x)=conj (recoveredPlace x) := by
  have ha (z : ℂ) (h : z.im≠0) : z.arg ≠ Real.pi := fun he => h (arg_eq_pi_iff.mp he).2
  have hb : (Complex.log (x.1 0)).im≠0 := by
    rw [Complex.log_im]
    exact fun he => hx (arg_eq_zero_iff.mp he).2
  change Complex.log (Complex.log (conj (x.1 0)))=conj (Complex.log (Complex.log (x.1 0)))
  rw [log_conj _ (ha _ hx),log_conj _ (ha _ hb)]

lemma Sight.reflected_border {β γ : Type} {m : Filter β} {s : Filter γ} {u : β→X} {w : γ→X}
    {a b : Bool} (hk : k=i ∨ k=prev i)
    (hu : Tendsto u m (L.sampleBorder y bg i a)) (hw : Tendsto w s (L.sampleBorder y bg i b))
    (he : map (star ∘ u) m ≤ map w s) : (borderSight hc hk hu).Reflected (borderSight hc hk hw) := by
  refine Reflected.of_mono (.of_forall fun δ S hS => ?_)
  change ∀ᶠ x in m,(star (u x),conj (recoveredPlace (u x))) ∈ S
  have hh : ∀ᶠ x in m,(star (u x),recoveredPlace (star (u x))) ∈ S := he (show {x | (x,recoveredPlace x)∈S} ∈ map w s from hS)
  filter_upwards [hh,hu.eventually (hc.off_axis i a)] with x hx he
  rwa [recoveredPlace_star _ he] at hx

namespace Register
variable {C : L.Register bg y}

theorem Mirrored.observed (hm : C.Mirrored) (hl : C.Linked) : (C.observed hc).Mirrored := by
  refine ⟨?_,hm.edges,hm.strict⟩
  intro q F hF
  have hv := (C.observed hc).fields_iff.mp hF
  have hf := hm.fields q F (C.fields_iff.mpr fun i hi s hs => hv i hi s (.inl hs))
  refine (C.observed hc).fields_iff.mpr ?_
  rintro k hk s (hs|⟨j,hj,b,hb,rfl⟩|⟨i,j,hj,hi,hk',b,hb,rfl⟩)
  · exact C.fields_iff.mp hf k hk s hs
  · obtain ⟨p,hp,he⟩ := hm.edges _ _ hj
    obtain ⟨_,a,ha⟩ := hl k p hp
    have hu : map (star ∘ j.before) j.l ≤ map p.before p.l := fun S hS => he.read (fun _ x _ => x∈S) hS
    exact (Sight.reflected_border hc (.inl rfl) hb.le ha.le hu).tests
      (hv k hk _ (C.sees_upper hc hp ha)) hc.symm
  obtain ⟨p,hp,he⟩ := hm.edges _ _ hj
  obtain ⟨ht,a,ha⟩ := hl i p hp
  have hn : i≠0 := by intro he;rw [he] at hi;simp at hi
  have hh := (ht.2 hn).single hc ha
  have hu : map (star ∘ j.after) j.l ≤ map p.after p.l := fun S hS => he.read (fun _ _ x => x∈S) hS
  exact (Sight.reflected_border hc (.inr hk') hb.le hh.le hu).tests
    (hv k hk _ (C.sees_lower hc hp hi hk' hh)) hc.symm

end Register
end Hilbert16.Flags.Layout
