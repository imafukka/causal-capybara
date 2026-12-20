module

public import Capybara.RegistryData

/-! Finite checks on projections of concrete run results. The pair represents the
exact integer ratio of a finite Python float. An absent value stays absent. -/

@[expose] public section
namespace Capybara

structure Result where
  requested : String
  returned : String
  status : String
  flow : List Nat
  assumptions : List String
  artifacts : List Nat
  references : List Nat
  pValue : Option (Int × Nat)
  se : Option (Int × Nat)
  low : Option (Int × Nat)
  high : Option (Int × Nat)

def Result.valid (r : Result) : Bool :=
  r.requested == r.returned && r.status == "ok" &&
  !r.flow.isEmpty && (r.flow.zip r.flow.tail).all (fun (a, b) => b ≤ a) &&
  !r.assumptions.isEmpty && r.assumptions.all (fun a =>
    ["assumed", "supported", "weakened", "untested", "not_applicable"].contains a) &&
  r.references.all (fun id => r.artifacts.contains id) &&
  r.pValue.all (fun (p, q) => q > 0 && 0 ≤ p && p ≤ (q : Int)) &&
  r.se.all (fun (a, b) => b > 0 && 0 ≤ a) &&
  match r.low, r.high with
  | none, none => true
  | some (a, b), some (c, d) => b > 0 && d > 0 && a * d ≤ c * b
  | _, _ => false

end Capybara
