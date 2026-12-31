import Stability
import Finite

namespace HalfBound.Strict
open SparseBoundary
set_option maxHeartbeats 2000000

theorem wide_strict {h : List ℕ} (hp : 16 ≤ h.length) (lo : ∀ i ∈ h, 3 ≤ i)
    (sum : h.sum+12=6*h.length) (hg : Graphic h)
    (wide : 6 ≤ h.length - 2*(h.count 3/2)) : T h ≤ (h.length-6)/2 := by
  by_contra! bad
  have peak : (h.length-4)/2 ≤ T h := by omega
  have few := bounds (δ:=0) (by omega) lo sum hg (by omega)
  rcases reduce hp lo sum hg with small|prepared
  · omega
  obtain ⟨N,x,y,w,d,s,order,hx,hy,hn,pair,hd,hw,sw,len,vol,run⟩ := prepared
  have result := must_pass hp lo sum hg peak order hx rfl hy (by omega) hn (by omega)
    pair hd hw sw (by omega)
  have bound := run _ (by omega : 5 ≤ (N+2*x+h.count 4+2*y-6)/2) (sound len vol result)
  omega

#print axioms wide_strict
end HalfBound.Strict
