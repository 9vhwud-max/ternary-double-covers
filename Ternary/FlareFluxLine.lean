import Ternary.FlareFluxEdges
namespace Ternary.FlareFlux
open Lower Chart SupportCode CometInd CometCore DawnMix EmberPattern EmberLedger Active Active.Refine Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat}

theorem transfer {a b : Point d → Nat} (x : Window d)
    (e : ∀ t, a t % 2 = b t % 2) : mass x a % 2 = mass x b % 2 := by
  have h : (fun t => a t + 2*(b t/2)) = fun t => b t + 2*(a t/2) := by
    funext t; have := e t;omega
  have v := congrArg (mass x) h
  rw [mass_add,mass_mul,mass_add,mass_mul] at v
  omega

private def two (n : Nat) := (n*n-n)/2

private theorem pairArith {a b c : Nat} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2)
    (h : (a+b+c)%2 = 0) :
    (a+b+c)/2 % 2 = (two a+two b+two c + (a*b + a*c + b*c))%2 ∧
    a%2 = (a*b+a*c)%2 ∧ b%2 = (a*b+b*c)%2 ∧ c%2 = (a*c+b*c)%2 := by
  have t : ∀ i j k : Fin 3, (i.val+j.val+k.val)%2 = 0 →
    (i.val+j.val+k.val)/2 % 2 =
      (two i.val+two j.val+two k.val + (i.val*j.val + i.val*k.val + j.val*k.val))%2 ∧
    i.val%2 = (i.val*j.val+i.val*k.val)%2 ∧ j.val%2 = (i.val*j.val+j.val*k.val)%2 ∧
    k.val%2 = (i.val*k.val+j.val*k.val)%2 := by decide +kernel
  exact t ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ h

theorem priceLine (x : Window d) (L : Triple d)
    (h : ∀ t, tri (fun i => tally (L i) t) % 2 = 0)
    (q : ∀ i t, tally (L i) t ≤ 2) :
    (tri (fun i => mass x (tally (L i))) / 2) % 2 ≤
      tri (fun i => duos (L i) (lit x)) + across L (lit x) ∧
    tri (fun i => mass x (tally (L i)) % 2) ≤ 2*across L (lit x) := by
  let a := tally (L 0)
  let b := tally (L 1)
  let c := tally (L 2)
  have w (t) := pairArith (q 0 t) (q 1 t) (q 2 t) (h t)
  have ab : mass x (fun t => a t*b t) % 2 = _ := acrossParity (L 0) (L 1) x
  have ac : mass x (fun t => a t*c t) % 2 = _ := acrossParity (L 0) (L 2) x
  have bc : mass x (fun t => b t*c t) % 2 = _ := acrossParity (L 1) (L 2) x
  constructor
  · have eq : (fun t => a t+b t+c t) = fun t => 2*((a t+b t+c t)/2) := by
      funext t; have e : (a t+b t+c t)%2 = 0 := h t; omega
    have u := congrArg (mass x) eq
    rw [mass_add,mass_add,mass_mul] at u
    have p := transfer (a:=fun t => (a t+b t+c t)/2)
      (b:=fun t => two (a t)+two (b t)+two (c t)+(a t*b t+a t*c t+b t*c t))
      x (fun t => (w t).1)
    have pa : mass x (fun t => two (a t)) % 2 = _ := withinParity (L 0) x
    have pb : mass x (fun t => two (b t)) % 2 = _ := withinParity (L 1) x
    have pc : mass x (fun t => two (c t)) % 2 = _ := withinParity (L 2) x
    simp only [mass_add] at p
    change (mass x a + mass x b + mass x c)/2 % 2 ≤ _
    simp only [tri,across]
    omega
  · have p := transfer (a:=a) (b:=fun t => a t*b t+a t*c t) x (fun t => (w t).2.1)
    have r := transfer (a:=b) (b:=fun t => a t*b t+b t*c t) x (fun t => (w t).2.2.1)
    have s := transfer (a:=c) (b:=fun t => a t*c t+b t*c t) x (fun t => (w t).2.2.2)
    simp only [mass_add] at p r s
    change mass x a%2 + mass x b%2 + mass x c%2 ≤ _
    unfold across
    omega

end Ternary.FlareFlux
