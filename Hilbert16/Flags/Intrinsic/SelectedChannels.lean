module

public import Hilbert16.Flags.Intrinsic.DeckSelect
public import Hilbert16.Flags.Sampling
public import Hilbert16.Flags.OutwardTest
public import Hilbert16.Flags.Intrinsic.JunctionRestriction

@[expose] public section

/-! Transport the active and transition tests of a registered
deck to a family of independent samples at exact contact. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n d k : ℕ}
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} [l.NeBot]

def Contains {m : Filter β} (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (T : L.TargetFamily m B (Y:=ι→ℂ)) (A p q : ℝ) :=
  ∀ i δ η,0 < δ → δ < η → Tendsto T.select (T.part A p i δ) (D.active bg B i A q η)

section
variable {m : Filter β} {D : L.Deck m ι} {T : L.TargetFamily m B (Y:=ι→ℂ)}

omit [l.NeBot] [Fintype ι] in
lemma Contains.overlap (h : D.Contains bg T A p q) {δ η : ℝ} (hd : 0 < δ) (he : δ < η) :
    Tendsto T.select (T.overlap A p i δ) (D.overlap bg B i A q η) :=
  tendsto_inf.mpr ⟨(h _ _ _ hd he).mono_left inf_le_left,(h _ _ _ hd he).mono_left inf_le_right⟩

theorem contains_of_shift (ht : Tendsto T.select m (late m B))
    (hr : T.Shift ((D.sample bg B).reindex ht) d)
    (hs : T.Attains bg univ) (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) :
    D.Contains bg T A p q := by
  intro i δ η hδ hη
  have hv : Tendsto id (T.part A p i δ) m := tendsto_id.mono_left inf_le_left
  refine tendsto_inf.mpr ⟨ht.mono_left inf_le_left,tendsto_principal.mpr ?_⟩
  have hx : ∀ᶠ x in T.part A p i δ,T.place x ∈ L.targetActive (T.anchor x) (T.background x) A B p i δ :=
    le_principal_iff.mp inf_le_right
  have hu := (hr.reindex hv).active (hs.reindex hv) hA hp hq hd hδ.le hη hx
  exact hu

end

theorem Contains.samples {m : Filter β} {T : L.TargetFamily m B (Y:=ι→ℂ)} {D : L.Deck m ι}
    (h : D.Contains bg T A p q) (H : D.Data bg y M A B q d k) {F : Point n (ι→ℂ) → ℂ}
    {z : β → Point n (ι→ℂ)} (hz : D.raw bg i ∘ T.select =ᶠ[m] z) (hf : (H.sight i).Tests F) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ S,samples L i z T.place bg F S (T.part A p i δ) := by
  obtain ⟨η,hη,hδ⟩ := ((TestPath.small_parameters one_pos).and hf).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hd
  obtain ⟨S,hS⟩ := hδ
  refine ⟨S,fun N => ?_⟩
  obtain ⟨r,hr,C,hC⟩ := hS N
  refine ⟨r,hr,C,?_⟩
  filter_upwards [(h i δ η hd.1 (hd.2.trans_lt (half_lt_self hη.1))).eventually hC,hz.filter_mono inf_le_left] with x hx he
  rw [← he];exact hx

variable (j : Junction n (ι→ℂ)) {m : Filter j.ι} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  {D : L.Deck m ι} {base : j.ι × ℂ → Point n (ι→ℂ)}
  {S : Set (SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}

attribute [local irreducible] sampleBorder
theorem Contains.transition (h : D.Contains bg T A p q) (H : D.Data bg y M A B q d k)
    (hH : H.packet base ∈ S) (hs : ∀ δ>0,j.l ≤ T.overlap A p i δ)
    (hb : D.raw bg i ∘ T.select =ᶠ[j.l] j.before)
    (ha : D.previous bg base i ∘ T.select =ᶠ[j.l] j.after)
    (hp : j.phase =ᶠ[j.l] coord i ∘ j.before) {side : Bool}
    (ht : Tendsto j.before j.l (L.sampleBorder y bg i side)) :
    ∃ e ∈ (Outward.mixedRegister S E).edge i.val,j.Refines e := by
  let s := map T.select j.l
  have hv : ∀ δ>0,s ≤ D.overlap bg B i A q δ := fun δ hd =>
    (h.overlap (half_pos hd) (half_lt_self hd)).mono_left (hs _ (half_pos hd))
  have he : (coord i ∘ D.raw bg i) ∘ T.select =ᶠ[j.l] j.phase := (hb.fun_comp (coord i)).trans hp.symm
  have hr : Tendsto (Complex.re ∘ coord i ∘ D.raw bg i) s atTop :=
    tendsto_map'_iff.mpr (j.large.congr' (he.symm.fun_comp Complex.re))
  have hu : Tendsto (D.raw bg i) s (L.sampleBorder y bg i side) := tendsto_map'_iff.mpr (ht.congr' hb.symm)
  let P := H.packet base
  let e := D.junction bg base i s hr
  refine ⟨e,?_,?_⟩
  · cases side
    · exact .inl (.inr ⟨P,hH,i,rfl,s,hr,⟨hv,hu⟩,rfl⟩)
    have hc : P.trace i s hr ∈ Outward.samples S E i := .inl ⟨P,hH,s,hr,hv,rfl⟩
    exact .inr ⟨i,rfl,.rfl,fun x => (D.a x.1,x.2),tendsto_inf.mpr
      ⟨Outward.enters hc,tendsto_comap_iff.mpr hu⟩⟩
  intro R hR
  change ∀ᶠ x in j.l,(j.phase x,j.before x,j.after x) ∈ R
  change ∀ᶠ x in j.l,(((coord i ∘ D.raw bg i) ∘ T.select) x,(D.raw bg i ∘ T.select) x,
    (D.previous bg base i ∘ T.select) x) ∈ R at hR
  filter_upwards [hR,hb,ha,he] with x hx hb ha hp
  rwa [hp,hb,ha] at hx

end Hilbert16.Flags.Layout.Deck
