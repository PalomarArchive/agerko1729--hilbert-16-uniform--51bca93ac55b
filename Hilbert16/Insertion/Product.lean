module

public import Hilbert16.Flags.Promotion

@[expose] public section

/-!
# Adding a genuinely independent log-width (§§4.6, 8.57)

The reference sequence may satisfy extra identities. The
new variable ranges over the whole real line even when
its values are exactly an old affine combination there.
-/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} (f : Frame α)

def lift : (α → ℝ) ↪ (α × ℝ → ℝ) :=
  ⟨fun x => x ∘ Prod.fst,fun _ _ h => funext fun a => congrFun h (a,0)⟩

def product : Frame (α × ℝ) := ⟨f.scales.map lift,f.dependent.map lift,f.ordinary.map lift⟩

theorem free : (product f).free = f.free.map lift := by simp [Frame.free,product,Finset.map_sdiff]
theorem nodes : (product f).nodes = f.nodes.map lift := by simp [Frame.nodes,product,Finset.map_union]
theorem coords : (product f).coords = f.coords.map lift := by
  unfold Frame.coords
  rw [free,Finset.map_union]
  rfl

variable {f} {l : Filter (α × ℝ)}
local notation "m" => map Prod.fst l

theorem valid (h : f.Valid m) : (product f).Valid l := by
  have hs : Separated l (product f).scales := by
    constructor
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      exact (h.scales.grows v hv).comp tendsto_map
    · intro x hx y hy hn
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
      exact (h.scales.order v hv w hw (fun h => hn (congrArg lift h))).imp
        (fun h => h.comp_tendsto tendsto_map) (fun h => h.comp_tendsto tendsto_map)
  refine ⟨hs,?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_map.mpr ⟨v,h.dep hv,rfl⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a,ha⟩ := h.ordinary v hv
    exact ⟨a,ha.comp tendsto_map⟩
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
  let P := Submodule.span ℝ ((product f).lower l (lift v))
  suffices ∀ z ∈ Submodule.span ℝ (f.lower m v), lift z ∈ P from this _ (h.triangular v hv)
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    apply Submodule.subset_span
    rcases hz with (⟨hz,he⟩ | hz) | rfl
    · exact .inl (.inl ⟨Finset.mem_map.mpr ⟨_,hz,rfl⟩,he.comp_tendsto tendsto_map⟩)
    · exact .inl (.inr (Finset.mem_map.mpr ⟨_,hz,rfl⟩))
    exact .inr rfl
  | zero => exact P.zero_mem
  | add x y _ _ hx hy => exact P.add_mem hx hy
  | smul a x _ hx => exact P.smul_mem _ hx

theorem decided (h : f.Decided m) : (product f).Decided l := by
  intro x hx y hy n
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
  exact h _ hv _ hu n

theorem heights (h : f.HeightOrder m) : (product f).HeightOrder l := by
  intro x hx y hy n
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hy
  exact h _ hv _ hu n

theorem saturated (h : f.Saturated m) : (product f).Saturated l := by
  intro d hd x hx he
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hd
  rw [free] at hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
  exact (h v hv u hu he).comp_tendsto tendsto_map

theorem extend {a : ℕ → α} {n} (M : Layout f (map a atTop) n) (w : ℕ → ℝ) :
    ∃ (σ : ℕ → ℕ) (g : Frame (α × ℝ)) (k : ℕ), StrictMono σ ∧ (product f).Extends g Prod.snd ∧
      Nonempty (Layout g (map (fun i => (a (σ i),w (σ i))) atTop) k) := by
  let b := fun i => (a i,w i)
  have he : map Prod.fst (map b atTop) = map a atTop := by rw [map_map]; rfl
  obtain ⟨σ,g,hσ,hh,hv,hs,hd⟩ := Frame.extend_heights b Prod.snd (valid (he.symm ▸ M.valid))
    (saturated (he.symm ▸ M.saturation)) (heights (he.symm ▸ M.heights))
  obtain ⟨k,hk⟩ := hv.layout hs hd
    ⟨lift (M.scale 0),hh.scales (Finset.mem_map.mpr ⟨_,(M.index 0).property,rfl⟩)⟩
  exact ⟨σ,g,k,hσ,hh,hk⟩

end Hilbert16.Insertion
