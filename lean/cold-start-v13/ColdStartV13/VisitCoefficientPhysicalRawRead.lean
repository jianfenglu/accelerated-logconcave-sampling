
import ColdStartV13.VisitCoefficientTrueObserve
import ColdStartV13.VisitCoefficientExactRatePrice
namespace ColdStartV13.VisitCoefficientPhysicalRawRead
open Set MeasureTheory Real
open ColdStartV13.GaussianSobolev ColdStartV13.QuadratureTensor
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGaussianJointStencilChart
open ColdStartV13.GainAngleFlow
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "Z"=>E×E

def Frows (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) (r q L:ℝ) (x:E) (Ψ:ℝ→Z→Z) (t v c:ℝ) (z:Z):E:=
  row A f p r (q^2) L x (v,c,Ψ t z)

def Qclock (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) (r q L:ℝ) (x:E) (Ψ:ℝ→Z→Z) (u v:ℝ) (z:Z):E:=
  derivWithin (fun t=>Frows A f p r q L x Ψ t v (1/2) z) unit u

def Qangle (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) (r q L:ℝ) (x:E) (Ψ:ℝ→Z→Z) (u v:ℝ) (z:Z):E:=
  tiltSlope A f p r (q^2) L x (v,1/2,Ψ u z)

def vec (φ:E≃E) (K:E→E→E) (H:E→E) (y:Z):Z:=
  (1/2:ℝ) • (-(fderiv ℝ φ.symm (φ y.1) (K y.1 y.2)),H y.1)

theorem clock_hasDeriv (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r q L b:ℝ} (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hA:ContDiffOn ℝ 1 (fun pt:AngleState E=>A pt.1 pt.2.1 pt.2.2.1 pt.2.2.2) (Ioo (-b) b ×ˢ univ))
    (Ψ:ℝ→Z→Z) (u v:ℝ) (z k:Z) (hΨ:HasDerivAt (fun t=>Ψ t z) k u)
    (dom:(v,1/2,Ψ u z)∈domain p (q^2) L b):
    HasDerivAt (fun t=>Frows A f p r q L x Ψ t v (1/2) z)
      (fderiv ℝ (row A f p r (q^2) L x) (v,1/2,Ψ u z) (0,0,k)) u:=by
  have h:=((row_c1 A f p hr x hf hA _ dom).contDiffAt ((domain_open p (q^2) L b).mem_nhds dom)).differentiableAt one_ne_zero
  simpa only [Frows,Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u v).prodMk ((hasDerivAt_const u (1/2:ℝ)).prodMk hΨ))

theorem clock_eval (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r q L b:ℝ} (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hA:ContDiffOn ℝ 1 (fun pt:AngleState E=>A pt.1 pt.2.1 pt.2.2.1 pt.2.2.2) (Ioo (-b) b ×ˢ univ))
    (Ψ:ℝ→Z→Z) (u v:ℝ) (hu:u∈unit) (z k:Z) (hΨ:HasDerivAt (fun t=>Ψ t z) k u)
    (dom:(v,1/2,Ψ u z)∈domain p (q^2) L b):
    Qclock A f p r q L x Ψ u v z=fderiv ℝ (row A f p r (q^2) L x) (v,1/2,Ψ u z) (0,0,k):=
  (clock_hasDeriv A f p hr x hf hA Ψ u v z k hΨ dom).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one u hu)

theorem stripe_eq (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r q L b:ℝ} (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hA:ContDiffOn ℝ 1 (fun pt:AngleState E=>A pt.1 pt.2.1 pt.2.2.1 pt.2.2.2) (Ioo (-b) b ×ˢ univ))
    (φ:E≃E) (hφ:ContDiff ℝ 1 φ)
    (hP:∀y:Z,(∫v in (0:ℝ)..1,gradeWeight p (q^2) v • row A f p r (q^2) L x (v,1/2,y))=r⁻¹ • (y.1-φ y.1))
    (dom:∀v∈unit,∀y:Z,(v,1/2,y)∈domain p (q^2) L b)
    (Ψ:ℝ→Z→Z) (u:ℝ) (hu:u∈unit) (z k:Z) (hΨ:HasDerivAt (fun t=>Ψ t z) k u):
    VisitCoefficientRawRatePieces.stripe p q (Qclock A f p r q L x Ψ u) z=
       r⁻¹ • (k.1-fderiv ℝ φ (Ψ u z).1 k.1) :=by
  rw [←VisitCoefficientTrueVelocityStripe.seed A f p hr x hf hA dom φ hφ hP (Ψ u z) k]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le zero_le_one] at hv
  exact congrArg (fun d:E=>gradeWeight p (q^2) v • d) (clock_eval A f p hr x hf hA Ψ u v hu z k hΨ (dom v hv _))

theorem actual (A:ℝ→ℝ→E→E→E) (f:ℝ→E→E) (p:ℕ) {r q L b:ℝ} (hr:0<r) (x:E)
    (hf:ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ:Set E)))
    (hA:ContDiffOn ℝ 1 (fun pt:AngleState E=>A pt.1 pt.2.1 pt.2.2.1 pt.2.2.2) (Ioo (-b) b ×ˢ univ))
    (dom:∀v∈unit,∀y:Z,(v,1/2,y)∈domain p (q^2) L b)
    (φ:E≃E) (hφ:ContDiff ℝ 1 φ) (hφi:ContDiff ℝ 1 φ.symm)
    (K:E→E→E) (H:E→E) (Ψ:ℝ→Z→Z)
    (hΨ:∀t∈unit,∀z,HasDerivAt (fun s=>Ψ s z) (vec φ K H (Ψ t z)) t)
    (hP:∀y:Z,(∫v in (0:ℝ)..1,gradeWeight p (q^2) v • row A f p r (q^2) L x (v,1/2,y))=r⁻¹ • (y.1-φ y.1))
    (hS:∀y:Z,(∫v in (0:ℝ)..1,gradeWeight p (q^2) v • tiltSlope A f p r (q^2) L x (v,1/2,y))=((q^2)^2/L) • K y.1 y.2)
    (hF:∀y:Z,row A f p r (q^2) L x (0,1/2,y)-row A f p r (q^2) L x (1,1/2,y)=H y.1)
    (hψ:0<(q^2)^2/L) (u:ℝ) (hu:u∈unit) (b₀ term:Bool) (z:Z):
    VisitCoefficientExactRatePrice.reference p q L r u (Frows A f p r q L x Ψ)
      (Qclock A f p r q L x Ψ u) (Qangle A f p r q L x Ψ u) b₀ term z=
        fderiv ℝ (VisitFreshSignedEndpoint.read φ b₀ term) (Ψ u z) (vec φ K H (Ψ u z)) :=
  VisitCoefficientTrueObserve.actual φ hφ hφi K H Ψ u hu hΨ z hr hψ _ _ _ _ b₀ term
    (stripe_eq A f p hr x hf hA φ hφ hP dom Ψ u hu z _ (hΨ u hu z)) (hS (Ψ u z)) (hF (Ψ u z))
end
end ColdStartV13.VisitCoefficientPhysicalRawRead
#print axioms ColdStartV13.VisitCoefficientPhysicalRawRead.clock_eval
#print axioms ColdStartV13.VisitCoefficientPhysicalRawRead.actual

