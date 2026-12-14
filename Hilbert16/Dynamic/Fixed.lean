module

public import Hilbert16.Dynamic.Joint
public import Hilbert16.Flags.ActiveJoint

@[expose] public section

/-! The all-orders identity theorem uses the expansion on a single
ray at a time. Here the individual starting shifts may depend on
the ray. Only the shift for the moving family has to be uniform. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {J K : Set Y} {ord : β × ℂ → Y} {g : Y → ℂ} {i : Fin (n+1)} {k : ℕ}

def FixedNear (ord : β × ℂ → Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ᶠ x in m, ∃ d, ((T.D x).moving.delay d).NearFits (fun u => ord (x,u.2)) D h

variable {T} {D E : Tree n Y q} {h : q ≤ n+1}

lemma FixedNear.delay (hf : T.FixedNear ord D h) (d : ℕ) : (T.delay d).FixedNear ord D h := hf

lemma NearFits.later (hf : (T.delay k).NearFits ord D h) {s : ℕ} (hk : k ≤ s) :
    (T.delay s).NearFits ord D h := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← T.delay_delay]
  exact hf.delay _

lemma Regular.delay {G : β × ℂ → ℂ} {O : β → Set ℂ} (hg : T.Regular i k O G) (d : ℕ) :
    (T.delay d).Regular i k O G := by
  have hl := T.delay_le d k O
  obtain ⟨C,hC,K,hK,hr⟩ := hg.growth
  obtain ⟨ε,he,r,hr',hc⟩ := hg.costs
  exact ⟨hg.smooth.filter_mono hl,⟨C,hC,K,hK,hr.filter_mono hl⟩,ε,he,r,hr',hc.filter_mono hl⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma OnBand.delay (ho : T.OnBand ord K i) (d : ℕ) : (T.delay d).OnBand ord K i :=
  ⟨ho.compact,ho.mem.filter_mono (T.delay_le _ _ _),ho.hol.filter_mono (T.delay_le _ _ _)⟩

lemma RegularInput.delay {O : β → Set ℂ} (hg : T.RegularInput i k O ord) (d : ℕ) :
    (T.delay d).RegularInput i k O ord := fun v => (hg v).delay d

theorem FixedNear.expands {D : Tree n Y (n+1)} (hf : T.FixedNear ord D le_rfl)
    (hl : D.Legal J) (hk : K ⊆ J) (ho : T.OnBand ord K 0) : T.Expands (T.bands ord J D) := by
  filter_upwards [hf,ho.fixed] with x hx ho
  obtain ⟨d,hd⟩ := hx
  exact (T.D x).expands_near d hl hd hk (ho.delay d)

lemma FixedNear.plus (hf : T.FixedNear ord D h) (hg : T.FixedNear ord E h) (hd : D.Legal J) (he : E.Legal J) :
    T.FixedNear ord (D.plus E) h := by
  filter_upwards [hf,hg] with x hx hy
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  exact ⟨max s t,(hs.later (le_max_left s t)).plus (ht.later (le_max_right s t)) hd he⟩

lemma FixedNear.product (hf : T.FixedNear ord D h) (hg : T.FixedNear ord E h) (hd : D.Legal J) (he : E.Legal J) :
    T.FixedNear ord (D.product E) h := by
  filter_upwards [hf,hg] with x hx hy
  obtain ⟨s,hs⟩ := hx
  obtain ⟨t,ht⟩ := hy
  exact ⟨max s t,(hs.later (le_max_left s t)).product (ht.later (le_max_right s t)) hd he⟩

lemma fixed_atom_motion [Driven drift] (h : q ≤ n+1) (e : Exponent q) (hA : 0 < A) (ho : T.OnBand ord K 0)
    (hg : AnalyticOnNhd ℂ g K) (hr : ∀ i, T.Regular i 0 (T.zone i) (g ∘ ord)) :
    T.FixedNear ord (Tree.atom h e g) h := by
  filter_upwards [ho.fixed,T.fixed_regular hr] with x hx hu
  refine ⟨0,?_⟩
  rw [delay_zero]
  exact ((T.D x).moving.fits_atom_motion h e hA hx hg hu).near

open Generated
lemma fixed_generated_motion [Driven drift] [FiniteDimensional ℂ Y] {P I : Type} [Fintype P] [Fintype I]
    {H : P → Space Y I ℂ → ℂ} (h : q ≤ n+1) (a : Generators q P I)
    (hA : 0 < A) (hb : ∀ j, Buffers A (extend h (a.step j)))
    (ho : T.OnBand ord J 0) (hs : ∀ i, T.RegularInput i 0 (T.zone i) ord)
    (ha : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (H u) (y,0)) : T.FixedNear ord (Tree.generated h a H) h := by
  filter_upwards [ho.fixed,eventually_all.mpr (fun i => (hs i).fixed)] with x hx hu
  refine ⟨0,?_⟩
  rw [delay_zero]
  exact ((T.D x).moving.fits_generated_motion h a hA hb hx hu ha).near

end Hilbert16.Flags.Layout.Moving
