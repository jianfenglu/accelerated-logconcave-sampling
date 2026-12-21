import ColdStartV13.V13SignedAngularActualAllOrderBundle
import ColdStartV13.VisitGaussianLiteralAngularMoment

namespace ColdStartV13.VisitGaussianActualOriginalMoment

/-- The one actual Angular witness used by both original Fit consumers.
The proof uses the original same-seed Gaussian moment, not a supplied cap. -/
theorem actual (ι:Type) [Fintype ι] [DecidableEq ι] :
    VisitGaussianLiteralAngularMoment.OriginalMoment ι := by
  intro U κ a r t ψ z hk ha hr hr1 hsmall hU hsc hLip m hmode hz hψ hT Y Q hQ hPhys x L k hkL
  exact SignedAngularActualAllOrder.actual_signed_rms
    hk ha hr hr1 hsmall hU hsc hLip m hmode hz hψ hT Y Q hQ hPhys x L k hkL

end ColdStartV13.VisitGaussianActualOriginalMoment

#print axioms ColdStartV13.VisitGaussianActualOriginalMoment.actual
