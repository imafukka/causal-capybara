module

public import Capybara.RegistryData
import Mathlib.Data.List.Nodup

public section
namespace Capybara.Registry

theorem python_correspondence :
    declarations = adapters ∧ adapters = pythonCards ∧ pythonCards = enabled :=
  ⟨rfl, rfl, rfl⟩

theorem teaching_cards : extra = disabled := rfl
theorem r_correspondence : rCards = rAdapters := rfl

theorem sizes : adapters.length = 70 ∧ extra.length = 23 ∧ rAdapters.length = 7 :=
  ⟨rfl, rfl, rfl⟩

theorem no_collisions : (adapters ++ extra).Nodup := by decide +kernel

theorem r_covered : rAdapters.Nodup ∧ ∀ id ∈ rAdapters, id ∈ adapters := by decide +kernel

theorem diagnostic_references : ∀ id ∈ referenced, id ∈ diagnostics := by decide +kernel

theorem explanation_references : ∀ key ∈ requiredKeys, key ∈ explainKeys := by decide +kernel

end Capybara.Registry
