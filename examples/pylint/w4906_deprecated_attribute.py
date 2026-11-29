from configparser import ParsingError

error = ParsingError("students.ini")
source = error.filename  # Error on this line
