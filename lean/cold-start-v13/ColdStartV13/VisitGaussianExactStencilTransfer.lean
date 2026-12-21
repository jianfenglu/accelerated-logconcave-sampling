import ColdStartV13.VisitGaussianPhysicalStencilCore

open Set Filter MeasureTheory
open ColdStartV13.QuadratureTensor ColdStartV13.Quadrature ColdStartV13.VisitGrid
open ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitGaussianExactStencilTransfer
noncomputable section
variable {Ω E:Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- Replace both exact continuous comparator rows by their seed-relative
physical positions. No approximation enters this rewriting. -/
theorem actual (μ:Measure Ω) [SFinite μ] (p:ℕ) (F:ℝ→ℝ→ℝ→Ω→E) (Dθ:ℝ→ℝ→Ω→E)
    {R L r δ BV BS:ℝ} (hL:0≤L) (hr:0≤r) (hδ:0≤δ) (hψ:0<R^2/L) (hBV:0≤BV) (hBS:0≤BS)
    (hα:((2^p:ℕ):ℝ)*alpha p R≤L):
    let m:ℕ:=2^p
    let Q:=fun u v z noise=>interpolateCube (m^2) m m (fun t x y=>F t x y noise) u v z
    let Qθ:=fun u v noise=>interpolateCubeSlopeZ (m^2) m m (fun t x y=>F t x y noise) u v (1/2)
    let Δ:=fun u v z noise=>Q u v z noise-F u v z noise
    let Δθ:=fun u v noise=>Qθ u v noise-Dθ u v noise
    (∀u∈unit,∀v∈unit,∀z∈unit,MemLp (Δ u v z) 2 μ ∧ VisitRMS.rms μ (Δ u v z)≤BV) →
    (∀u∈unit,∀v∈unit,MemLp (Δθ u v) 2 μ ∧ VisitRMS.rms μ (Δθ u v)≤BS) →
    (∀u∈unit,∀v∈unit,∀z∈unit,Measurable (Δ u v z)) →
    (∀u∈unit,∀v∈unit,Measurable (Δθ u v)) →
    (∀noise,∀u∈unit,∀z∈unit,ContinuousOn (fun v=>Δ u v z noise) unit) →
    (∀noise,∀v∈unit,∀z∈unit,ContinuousOn (fun u=>Δ u v z noise) unit) →
    (∀noise,∀u∈unit,∀v∈unit,ContinuousOn (fun z=>Δ u v z noise) unit) →
    (∀noise,ContinuousOn (fun p:ℝ×ℝ=>Δθ p.1 p.2 noise) (unit ×ˢ unit)) →
    ∀u∈unit,∀v∈unit,∀z∈unit,∀w₀ g₀ w g:Ω→E,
      let T:=fun (j:Cube p) noise=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2) noise
      let D:=fun t k b noise=>∫ x in (0:ℝ)..k,gradeWeight p R x • F t x b noise
      let S:=fun noise=>∫t in (0:ℝ)..u,∫x in (0:ℝ)..1,gradeWeight p R x • Dθ t x noise
      let G:=fun noise=>∫t in (0:ℝ)..u,F t 0 (1/2) noise-F t 1 (1/2) noise
      let Z:=fun b noise=>∫t in (0:ℝ)..b,F u 0 t noise
      (∀z₀,w₀ z₀+r • (D u 1 (1/2) z₀-D 0 1 (1/2) z₀-D u v z z₀)-(δ/(R^2/L)) • S z₀=w z₀) →
      (∀z₀,g₀ z₀+δ • G z₀+(r*(R^2/L)) • (Z z z₀-Z (1/2) z₀)=g z₀) →
      let Werr:=fun noise=>w₀ noise+(∑j,thetaW p r δ R L u v z j • T j noise)-w noise
      let Gerr:=fun noise=>g₀ noise+(∑j,thetaG p r δ R L u z j • T j noise)-g noise
      (MemLp Werr 2 μ ∧ VisitRMS.rms μ Werr≤(3*r)*(L*BV)+(δ/(R^2/L))*(L*BS)) ∧
        (MemLp Gerr 2 μ ∧ VisitRMS.rms μ Gerr≤δ*(2*BV)+(2*r*(R^2/L))*BV):=by
  intro m Q Qθ Δ Δθ hV hS hVm hSm hvC huC hzC hSC u hu v hv z hz w₀ g₀ w g T D S G Z hW hG Werr Gerr
  have eW:Werr=(fun noise=>(∑j,thetaW p r δ R L u v z j • T j noise)-
        (r • (D u 1 (1/2) noise-D 0 1 (1/2) noise-D u v z noise)-(δ/(R^2/L)) • S noise)):=by
    funext noise;dsimp only [Werr];rw [←hW noise];abel
  have eG:Gerr=(fun noise=>(∑j,thetaG p r δ R L u z j • T j noise)-
        (δ • G noise+(r*(R^2/L)) • (Z z noise-Z (1/2) noise))):=by
    funext noise;dsimp only [Gerr];rw [←hG noise];abel
  rw [eW,eG]
  exact VisitGaussianAnalyticStencil.price μ p F Dθ hL hr hδ hψ hBV hBS hα
    hV hS hVm hSm hvC huC hzC hSC u hu v hv z hz
end
end ColdStartV13.VisitGaussianExactStencilTransfer
#print axioms ColdStartV13.VisitGaussianExactStencilTransfer.actual

