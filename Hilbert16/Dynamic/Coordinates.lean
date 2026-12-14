module

public import Hilbert16.Dynamic.Charge
public import Hilbert16.Flags.BandComposition

@[expose] public section

/-! Regularity of a finite dimensional input is tested by its linear coordinates.
Analytic functions of such an input remain regular on compact subsets of their domain. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Generated
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {i : Fin (n+1)} {k : ℕ} {O : β → Set ℂ} {ord : β × ℂ → Y}

def RegularInput (i : Fin (n+1)) (k : ℕ) (O : β → Set ℂ) (ord : β × ℂ → Y) : Prop :=
  ∀ v : Y →L[ℂ] ℂ, T.Regular i k O (v ∘ ord)

variable {T}
lemma RegularInput.restrict {h} {P : β → Set ℂ} (hg : T.RegularInput i k O ord)
    (hle : T.points h P ≤ T.points k O) : T.RegularInput i h P ord :=
  fun v => (hg v).restrict hle

lemma RegularInput.linear (hg : T.RegularInput i k O ord) (v : Y →L[ℂ] X) :
    T.RegularInput i k O (v ∘ ord) :=
  fun t => hg (t.comp v)

variable [m.NeBot]

lemma RegularInput.prod {v : β × ℂ → X} (hg : T.RegularInput i k O ord) (hv : T.RegularInput i k O v)
    (hn : ∀ᶠ x in T.points k O, 0 ≤ T.re i x) : T.RegularInput i k O (fun x => (ord x,v x)) := by
  intro a
  let F := a.comp (ContinuousLinearMap.inl ℂ Y X)
  let G := a.comp (ContinuousLinearMap.inr ℂ Y X)
  have he : a ∘ (fun x => (ord x,v x)) = F ∘ ord + G ∘ v := by
    funext x
    change a (ord x,v x) = a (ord x,0) + a (0,v x)
    rw [← map_add]
    simp
  rw [he]
  exact (hg F).add (hv G) hn

lemma RegularInput.pi {I : Type} [Fintype I] {G : I → β × ℂ → ℂ}
    (hg : ∀ j, T.Regular i k O (G j)) (hn : ∀ᶠ x in T.points k O, 0 ≤ T.re i x) :
    T.RegularInput i k O (fun x j => G j x) := by
  classical
  intro a
  have he : a ∘ (fun x j => G j x) = ∑ j, (fun _ => a (Pi.single j 1)) * G j := by
    funext x
    rw [comp_apply,Finset.sum_apply,CauchyGreen.eval_complex a]
    rfl
  rw [he]
  exact Regular.sum (fun j _ => (Regular.constant _).mul (hg j)) hn

theorem RegularInput.tuple {I : Type} [Fintype I] {G : I → β × ℂ → Y}
    (hg : ∀ j, T.RegularInput i k O (G j)) (hn : ∀ᶠ x in T.points k O, 0 ≤ T.re i x) :
    T.RegularInput i k O (fun x j => G j x) := by
  classical
  intro a
  let v (j : I) := a.comp (ContinuousLinearMap.single ℂ (fun _ : I => Y) j)
  have he : a ∘ (fun x j => G j x) = ∑ j, v j ∘ G j := by
    funext x
    rw [comp_apply,Finset.sum_apply]
    change a (fun j => G j x) = ∑ j, a (Pi.single j (G j x))
    rw [← map_sum,Finset.univ_sum_single (fun j => G j x)]
  rw [he]
  exact Regular.sum (fun j _ => hg j (v j)) hn

omit [m.NeBot] in
lemma RegularInput.of_hol {K : Set Y} (hg : ∀ᶠ x in T.points k O, AnalyticAt ℂ (fun w => ord (x.1,w)) x.2)
    (hc : IsCompact K) (hv : ∀ᶠ x in T.points k O, ord x ∈ K) : T.RegularInput i k O ord := by
  intro a
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn a.continuous.continuousOn
  exact .of_hol (hg.mono fun x h => (a.analyticAt _).comp h) (.bounded (hv.mono fun x hx => hC _ hx))

variable [FiniteDimensional ℂ Y] {K : Set Y}
theorem RegularInput.apply (hg : T.RegularInput i k O ord) (hc : IsCompact K) (hv : ∀ᶠ x in T.points k O, ord x ∈ K)
    {F : Y → ℂ} (ha : AnalyticOnNhd ℂ F K) : T.Regular i k O (F ∘ ord) := by
  let e := (Module.finBasis ℂ Y).equivFun.toContinuousLinearEquiv
  let G := fun j x => e (ord x) j
  have hr (j) : T.Regular i k O (G j) :=
    hg ((ContinuousLinearMap.proj j).comp e.toContinuousLinearMap)
  have hf : AnalyticOnNhd ℂ (F ∘ e.symm) (e '' K) := by
    rintro _ ⟨u,hu,rfl⟩
    exact (ha _ hu).comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _)
  have he : F ∘ ord = fun x => (F ∘ e.symm) (fun j => G j x) := by
    funext x
    exact (congrArg F (e.symm_apply_apply (ord x))).symm
  rw [he]
  exact Regular.compose hr (hc.image e.continuous) (hv.mono fun _ hx => mem_image_of_mem e hx) hf

theorem RegularInput.comp (hg : T.RegularInput i k O ord) (hc : IsCompact K) (hv : ∀ᶠ x in T.points k O, ord x ∈ K)
    {F : Y → X} (ha : AnalyticOnNhd ℂ F K) : T.RegularInput i k O (F ∘ ord) :=
  fun v => hg.apply hc hv (F := v ∘ F) (fun _ hy => (v.analyticAt _).comp (ha _ hy))

theorem RegularInput.comp_small [FiniteDimensional ℂ X] {u : β × ℂ → X}
    (hg : T.RegularInput i k O (fun x => (ord x,u x))) (hc : IsCompact K)
    (hv : ∀ᶠ x in T.points k O, ord x ∈ K) (hu : Tendsto u (T.points k O) (𝓝 0))
    {F : Y × X → ℂ} (ha : ∀ y ∈ K, AnalyticAt ℂ F (y,0)) :
    T.Regular i k O (fun x => F (ord x,u x)) := by
  obtain ⟨S,hS,hs,ht⟩ := exists_compact_between (hc.prod (isCompact_singleton (x := (0:X))))
    (isOpen_analyticAt ℂ F) (by rintro ⟨y,z⟩ ⟨hy,hz⟩; change z = 0 at hz; subst z; exact ha _ hy)
  refine hg.apply hS ?_ ht
  refine eventually_compact hc hv fun v hv y hy hh => ?_
  exact (hh.prodMk_nhds (hu.mono_left hv)).eventually (mem_interior_iff_mem_nhds.mp (hs ⟨hy,rfl⟩))


omit [m.NeBot] in
lemma RegularInput.fixed (hg : T.RegularInput i k (T.zone i) ord) :
    ∀ᶠ x in m, (T.D x).moving.RegularInput i 0 ((T.D x).moving.zone i) (fun u => ord (x,u.2)) := by
  let e := (Module.finBasis ℂ Y).equivFun.toContinuousLinearEquiv
  let G := fun j x => e (ord x) j
  have hr (j) : T.Regular i k (T.zone i) (G j) :=
    hg ((ContinuousLinearMap.proj j).comp e.toContinuousLinearMap)
  filter_upwards [eventually_all.mpr (fun j => (hr j).fixed)] with x hx
  let H := (T.D x).moving
  have hv : H.RegularInput i 0 (H.zone i) (fun u => e (ord (x,u.2))) :=
    RegularInput.pi (fun j => (hx j).moving) ((H.re_large i 0).eventually_ge_atTop 0)
  have ht := hv.linear e.symm.toContinuousLinearMap
  simpa only [Function.comp_def,ContinuousLinearEquiv.coe_coe,e.symm_apply_apply] using ht

end Hilbert16.Flags.Layout.Moving
