class Student:
    """A student with a name."""

    number_of_students = 0

    def __init__(self, name: str) -> None:
        self.name = name

    def rename(self, new_name: str) -> None:
        """Change this student's name to new_name."""
        self = new_name  # Error on this line

    @classmethod
    def add_student(cls) -> None:
        """Increase the number of students by one."""
        cls = cls.number_of_students + 1  # Error on this line
