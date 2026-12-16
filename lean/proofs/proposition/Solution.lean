import Target
import Erdos725Squares

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, ErdosLatinSquares.count, ErdosLatinSquares.asymptotic,
    Erdos725.L] using Erdos725Target.latinSquares
