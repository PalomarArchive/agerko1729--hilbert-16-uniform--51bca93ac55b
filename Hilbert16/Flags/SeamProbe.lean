module

public import Hilbert16.Flags.SeamCurve

@[expose] public section

/-! Uniform tests of finite jets over the real seam.
Numerical bounds on this filter pass to single anchors. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.RealProfile
open Complexify ImplicitJet
variable {α β ι : Type} [Fintype ι] {e : Filter (α × ℝ)} {m : Filter β} {v y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "R" => ℝ × (ι → ℝ)
local notation "E" => ℂ × (ι → ℂ)
local notation "Z" => (α × ℝ) × (ι → ℝ)
local notation "Ω" => SProd.sprod e (𝓝 y)
variable {a : β → α} {u : β→ℝ} {φ : β→ℂ→ι→ℂ} {N : ℕ} {F G : α → ℂ × (ι→ℂ) → ℂ}
local notation "z₀" => (ofReal ∘ u)
variable {l : Filter α} {B : ℝ}
local notation "𝒞" => (α × ℝ) × (ℂ → (ι→ℂ))


def moving (l : Filter α) (B : ℝ) := l ×ˢ 𝓟 (Ici (-B))
def fixed (a : α) := map (fun u : ℝ => (a,u)) atTop

def data (N : ℕ) (x : 𝒞) := (x.1,x.2 x.1.2,fun j : Fin N => iteratedDeriv (j.val+1) x.2 (x.1.2:ℂ))
def valid (x : 𝒞) := AnalyticAt ℂ x.2 (x.1.2:ℂ) ∧ ∀ᶠ w:ℝ in 𝓝 x.1.2,lift (retract (x.2 w)) = x.2 w

def probes (e : Filter (α × ℝ)) (y : ι→ℝ) (N : ℕ) : Filter 𝒞 :=
  comap (data N) (e ×ˢ 𝓝 (lift y,0)) ⊓ 𝓟 {x | valid x}
local notation "𝒫" => probes e y N

lemma data_limit : Tendsto (data N) 𝒫 (e ×ˢ 𝓝 (lift y,0)) := tendsto_comap.mono_left inf_le_left
lemma positions : Tendsto Prod.fst 𝒫 e := by
  change Tendsto (Prod.fst ∘ data N) _ _
  exact tendsto_fst.comp data_limit

theorem arcs : Curves 𝒫 (Prod.snd ∘ Prod.fst) Prod.snd y N := by
  have h := tendsto_snd.comp (data_limit (N:=N) (y:=y) (e:=e))
  refine ⟨le_principal_iff.mp inf_le_right,(continuous_fst.tendsto _).comp h,?_⟩
  intro k hk hN
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let j : Fin N := ⟨k,hN⟩
  exact ((continuous_apply j).tendsto _).comp ((continuous_snd.tendsto _).comp h)

lemma Curves.probes (h : Curves m u φ y N) (ha : Tendsto (fun x => (a x,u x)) m e) :
    Tendsto (fun x => ((a x,u x),φ x)) m 𝒫 := by
  have ht : Tendsto (fun x (j : Fin N) => iteratedDeriv (j.val+1) (φ x) (u x:ℂ)) m (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => h.stops (j.val+1) (by omega) j.isLt
  refine le_inf ?_ (tendsto_principal.mpr h.regular)
  exact tendsto_comap_iff.mpr (ha.prodMk (h.limit.prodMk_nhds ht))

lemma fixed_event {P : α × ℝ → Prop} (h : ∀ᶠ x in moving l B,P x) :
    ∀ᶠ a in l,∀ᶠ x in fixed a,P x := by
  obtain ⟨V,hV,W,hW,h⟩ := mem_prod_iff.mp h
  filter_upwards [hV] with a ha
  exact eventually_map.mpr ((eventually_ge_atTop (-B)).mono fun u hu => h ⟨ha,hW hu⟩)

lemma fixed_prod {γ : Type} {s : Filter γ} {P : (α × ℝ) × γ → Prop} (h : ∀ᶠ x in moving l B ×ˢ s,P x) :
    ∀ᶠ a in l,∀ᶠ x in fixed a ×ˢ s,P x := by
  obtain ⟨V,hV,W,hW,h⟩ := mem_prod_iff.mp h
  exact (fixed_event hV).mono fun _ hv => mem_prod_iff.mpr ⟨V,hv,W,hW,h⟩

theorem fixed_probes {P : 𝒞 → Prop} (h : ∀ᶠ x in probes (moving l B) y N,P x) :
    ∀ᶠ a in l,∀ᶠ x in probes (fixed a) y N,P x := by
  unfold probes at *
  have hh := eventually_comap.mp (eventually_inf_principal.mp h)
  exact (fixed_prod hh).mono fun _ ht => eventually_inf_principal.mpr (eventually_comap.mpr ht)

end Hilbert16.Flags.RealProfile


